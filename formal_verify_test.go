//go:build formalverify

package sqllexer

import (
	"encoding/json"
	"fmt"
	"io/fs"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"unicode/utf8"
)

var allDBMS = []DBMSType{
	"",
	DBMSPostgres,
	DBMSMySQL,
	DBMSSQLServer,
	DBMSOracle,
	DBMSDB2,
	DBMSSnowflake,
}

func dbmsLabel(d DBMSType) string {
	if d == "" {
		return "default"
	}
	return string(d)
}

func scanAll(input string, dbms DBMSType) (tokens []Token, finalCursor int, panicking any) {
	defer func() {
		if r := recover(); r != nil {
			panicking = r
		}
	}()
	lexer := New(input, WithDBMS(dbms))
	maxSteps := len(input) + 2
	for step := 0; step < maxSteps; step++ {
		before := lexer.cursor
		tok := lexer.Scan()
		if tok.Type == EOF {
			return tokens, lexer.cursor, nil
		}
		if lexer.cursor <= before {
			return tokens, lexer.cursor, fmt.Sprintf("cursor stalled at %d -> %d on token {%v %q}", before, lexer.cursor, tok.Type, tok.Value)
		}
		if lexer.cursor > len(input) {
			return tokens, lexer.cursor, fmt.Sprintf("cursor out of bounds %d > %d on token {%v %q}", lexer.cursor, len(input), tok.Type, tok.Value)
		}
		tokens = append(tokens, *tok)
	}
	return tokens, lexer.cursor, fmt.Sprintf("exceeded max steps %d (non-termination)", maxSteps)
}

func stripASCIIWhitespace(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case ' ', '\t', '\n', '\r':
			continue
		default:
			b.WriteByte(s[i])
		}
	}
	return b.String()
}

func checkLosslessPartition(input string, dbms DBMSType, tokens []Token) error {
	var joined strings.Builder
	joined.Grow(len(input))
	for _, tok := range tokens {
		joined.WriteString(tok.Value)
	}
	got := joined.String()
	if got == input {
		return nil
	}
	if dbms == DBMSMySQL && stripASCIIWhitespace(got) == stripASCIIWhitespace(input) {
		return nil
	}
	return fmt.Errorf("concatenated tokens %q != input %q", got, input)
}

func enumerateStrings(alphabet []string, minLen, maxLen int, fn func(string)) {
	var rec func(depth, target int, buf []string)
	rec = func(depth, target int, buf []string) {
		if depth == target {
			fn(strings.Join(buf, ""))
			return
		}
		for _, sym := range alphabet {
			buf[depth] = sym
			rec(depth+1, target, buf)
		}
	}
	for l := minLen; l <= maxLen; l++ {
		rec(0, l, make([]string, l))
	}
}

func TestFormalVerifyExhaustiveBytesAndUnicode(t *testing.T) {
	t.Run("All256SingleBytes", func(t *testing.T) {
		var buf [1]byte
		for b := 0; b < 256; b++ {
			buf[0] = byte(b)
			s := string(buf[:])
			for _, dbms := range allDBMS {
				tokens, cursor, problem := scanAll(s, dbms)
				if problem != nil {
					t.Fatalf("dbms=%s byte=0x%02x: %v", dbmsLabel(dbms), b, problem)
				}
				if cursor != 1 {
					t.Fatalf("dbms=%s byte=0x%02x: EOF at cursor=%d != 1", dbmsLabel(dbms), b, cursor)
				}
				if err := checkLosslessPartition(s, dbms, tokens); err != nil {
					t.Fatalf("dbms=%s byte=0x%02x: %v", dbmsLabel(dbms), b, err)
				}
			}
		}
	})

	t.Run("All65536BytePairs", func(t *testing.T) {
		var failCount int
		var firstFail string
		var buf [2]byte
		for b0 := 0; b0 < 256; b0++ {
			buf[0] = byte(b0)
			for b1 := 0; b1 < 256; b1++ {
				buf[1] = byte(b1)
				s := string(buf[:])
				for _, dbms := range allDBMS {
					tokens, cursor, problem := scanAll(s, dbms)
					if problem != nil {
						failCount++
						if firstFail == "" {
							firstFail = fmt.Sprintf("dbms=%s pair=(0x%02x,0x%02x) %q: %v", dbmsLabel(dbms), b0, b1, s, problem)
						}
						continue
					}
					if cursor != 2 {
						failCount++
						if firstFail == "" {
							firstFail = fmt.Sprintf("dbms=%s pair=(0x%02x,0x%02x) %q: cursor=%d != 2", dbmsLabel(dbms), b0, b1, s, cursor)
						}
						continue
					}
					if err := checkLosslessPartition(s, dbms, tokens); err != nil {
						failCount++
						if firstFail == "" {
							firstFail = fmt.Sprintf("dbms=%s pair=(0x%02x,0x%02x) %q: %v", dbmsLabel(dbms), b0, b1, s, err)
						}
					}
				}
			}
		}
		if failCount > 0 {
			t.Errorf("2-byte pair sweep failed on %d cases; minimal counterexample: %s", failCount, firstFail)
		}
	})

	t.Run("AutoDiscoveredEquivalenceClasses_Len3", func(t *testing.T) {
		contexts := []string{"", "'", `"`, "`", `\`, "-", "/", "$", "=", "a", "0", "q'"}
		sigToRep := make(map[string]byte)
		var reps []string
		for b := 1; b < 256; b++ {
			var sig strings.Builder
			for _, dbms := range allDBMS {
				for _, ctx := range contexts {
					s := ctx + string([]byte{byte(b)}) + "x"
					toks, cursor, problem := scanAll(s, dbms)
					if problem != nil {
						sig.WriteString("P|")
						continue
					}
					fmt.Fprintf(&sig, "%d:", cursor)
					for _, tok := range toks {
						fmt.Fprintf(&sig, "%d/%d,", tok.Type, len(tok.Value))
					}
					sig.WriteByte('|')
				}
			}
			key := sig.String()
			if _, exists := sigToRep[key]; !exists {
				sigToRep[key] = byte(b)
				reps = append(reps, string([]byte{byte(b)}))
			}
		}
		t.Logf("Auto-discovered %d distinct non-NUL byte equivalence classes across 7 DBMS x %d contexts", len(reps), len(contexts))

		if len(reps) > 50 {
			t.Fatalf("unexpectedly high number of byte equivalence classes (%d); review lexer dispatch", len(reps))
		}
		var failCount int
		var firstFail string
		enumerateStrings(reps, 3, 3, func(s string) {
			for _, dbms := range allDBMS {
				tokens, cursor, problem := scanAll(s, dbms)
				if problem != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, problem)
					}
					continue
				}
				if cursor != len(s) {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: cursor=%d != %d", dbmsLabel(dbms), s, cursor, len(s))
					}
					continue
				}
				if err := checkLosslessPartition(s, dbms, tokens); err != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, err)
					}
				}
			}
		})
		if failCount > 0 {
			t.Errorf("Auto-discovered equivalence-class len-3 sweep failed on %d cases; minimal counterexample: %s", failCount, firstFail)
		}
	})

	t.Run("UnicodeCategoriesAndMalformedUTF8", func(t *testing.T) {
		validUnicodeSamples := []struct {
			name string
			sym  string
		}{
			{"Lu_LatinUpper", "É"},
			{"Ll_LatinLower", "é"},
			{"Lt_Titlecase", "ǅ"},
			{"Lm_ModifierLetter", "ʰ"},
			{"Lo_CJK", "世"},
			{"Nd_ArabicDigit", "٠"},
			{"Nl_RomanNumeral", "Ⅰ"},
			{"No_Superscript", "²"},
			{"Pc_Undertie", "‿"},
			{"Pd_EmDash", "—"},
			{"Ps_FullwidthLParen", "（"},
			{"Pe_FullwidthRParen", "）"},
			{"Po_FullwidthComma", "，"},
			{"Sm_PlusMinus", "±"},
			{"Sc_Euro", "€"},
			{"So_Emoji", "🔥"},
			{"Zs_NBSP", "\u00a0"},
			{"Zl_LineSep", "\u2028"},
			{"Zp_ParaSep", "\u2029"},
			{"Cc_VerticalTab", "\x0b"},
			{"Cc_FormFeed", "\x0c"},
			{"Cf_ZWSP", "\u200b"},
			{"Cf_BOM", "\ufeff"},
			{"Mn_CombiningAcute", "\u0301"},
		}

		wrappers := []struct {
			name string
			wrap func(string) string
		}{
			{"standalone", func(u string) string { return u }},
			{"in_ident", func(u string) string { return "SELECT a" + u + "b FROM t" }},
			{"start_ident_func", func(u string) string { return "SELECT " + u + "(1) FROM t" }},
			{"in_double_quote", func(u string) string { return `SELECT "a` + u + `b" FROM t` }},
			{"in_single_quote", func(u string) string { return `SELECT 'a` + u + `b' FROM t` }},
			{"in_dollar_tag", func(u string) string { return "SELECT $" + u + "$secret$" + u + "$" }},
			{"in_oracle_alt_quote", func(u string) string { return "SELECT q'" + u + "secret" + u + "'" }},
			{"in_comment", func(u string) string { return "/* " + u + " */ SELECT 1" }},
			{"in_mysql_spaced_ident", func(u string) string { return "SELECT a . " + u + " FROM t" }},
		}

		var splitFails []string
		for _, sample := range validUnicodeSamples {
			for _, w := range wrappers {
				input := w.wrap(sample.sym)
				for _, dbms := range allDBMS {
					tokens, cursor, problem := scanAll(input, dbms)
					if problem != nil {
						splitFails = append(splitFails, fmt.Sprintf("[dbms=%s %s/%s]: %v", dbmsLabel(dbms), sample.name, w.name, problem))
						continue
					}
					if cursor != len(input) {
						splitFails = append(splitFails, fmt.Sprintf("[dbms=%s %s/%s]: cursor=%d != len=%d", dbmsLabel(dbms), sample.name, w.name, cursor, len(input)))
						continue
					}
					if err := checkLosslessPartition(input, dbms, tokens); err != nil {
						splitFails = append(splitFails, fmt.Sprintf("[dbms=%s %s/%s]: %v", dbmsLabel(dbms), sample.name, w.name, err))
						continue
					}
					for i, tok := range tokens {
						if !utf8.ValidString(tok.Value) {
							splitFails = append(splitFails, fmt.Sprintf("[dbms=%s %s/%s] valid UTF-8 split into invalid token[%d] {%v %q} from %q",
								dbmsLabel(dbms), sample.name, w.name, i, tok.Type, tok.Value, input))
							break
						}
					}
				}
			}
		}
		if len(splitFails) > 0 {
			t.Errorf("Unicode UTF-8 integrity failed on %d cases (showing up to 8):\n  %s",
				len(splitFails), strings.Join(splitFails[:min(8, len(splitFails))], "\n  "))
		}

		malformed := []string{
			"\x80",
			"\xc2",
			"\xe4\xb8",
			"\xf0\x9f\x94",
			"\xc0\xaf",
			"\xed\xa0\x80",
			"\xff",
			"SELECT 'a\xe4\xb8' FROM t",
			"SELECT \"a\xe4\xb8\" FROM t",
			"SELECT a\xff FROM t",
			"SELECT $\xff$x$\xff$",
			"SELECT q'\xff'x' FROM t",
		}
		for _, m := range malformed {
			for _, dbms := range allDBMS {
				tokens, cursor, problem := scanAll(m, dbms)
				if problem != nil {
					t.Errorf("malformed UTF-8 [dbms=%s] %q: %v", dbmsLabel(dbms), m, problem)
				} else if cursor != len(m) {
					t.Errorf("malformed UTF-8 [dbms=%s] %q: cursor=%d != len=%d", dbmsLabel(dbms), m, cursor, len(m))
				} else if err := checkLosslessPartition(m, dbms, tokens); err != nil {
					t.Errorf("malformed UTF-8 [dbms=%s] %q: %v", dbmsLabel(dbms), m, err)
				}
			}
		}
	})
}

func TestFormalVerifyLexerSoundness(t *testing.T) {
	t.Run("LosslessPartition_Len1to4_CoreAlphabet", func(t *testing.T) {
		alphabet := []string{
			"'", `"`, "`", `\`, "$", "-", "/", "*", "#", "=",
			":", ".", "0", "q", "\xff",
		}
		var firstFail string
		var failCount int
		enumerateStrings(alphabet, 1, 4, func(s string) {
			for _, dbms := range allDBMS {
				tokens, cursor, problem := scanAll(s, dbms)
				if problem != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, problem)
					}
					continue
				}
				if cursor != len(s) {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: cursor=%d != len=%d", dbmsLabel(dbms), s, cursor, len(s))
					}
					continue
				}
				if err := checkLosslessPartition(s, dbms, tokens); err != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, err)
					}
				}
			}
		})
		if failCount > 0 {
			t.Errorf("Lexer lossless partitioning failed on %d cases; minimal counterexample: %s", failCount, firstFail)
		}
	})

	t.Run("TerminationAndBounds_Len1to3_FullAlphabetWithNUL", func(t *testing.T) {
		alphabet := []string{
			"'", `"`, "`", `\`, "$", "-", "/", "*", "#", "=",
			"@", ":", ".", "0", "a", "q", " ", "(", "\x00", "\xff",
		}
		var firstFail string
		var failCount int
		enumerateStrings(alphabet, 1, 3, func(s string) {
			for _, dbms := range allDBMS {
				tokens, cursor, problem := scanAll(s, dbms)
				if problem != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, problem)
					}
					continue
				}
				if cursor != len(s) {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: EOF at cursor=%d != len=%d", dbmsLabel(dbms), s, cursor, len(s))
					}
					continue
				}
				if err := checkLosslessPartition(s, dbms, tokens); err != nil {
					failCount++
					if firstFail == "" {
						firstFail = fmt.Sprintf("dbms=%s input=%q: %v", dbmsLabel(dbms), s, err)
					}
				}
			}
		})
		if failCount > 0 {
			t.Errorf("Lexer NUL-inclusive termination/partitioning failed on %d cases; minimal counterexample: %s", failCount, firstFail)
		}
	})

	t.Run("OracleInvalidUTF8Delimiter_CursorAdvance", func(t *testing.T) {
		input := "SELECT q'\xff\xff', 'SECRET99'"
		tokens, _, problem := scanAll(input, DBMSOracle)
		if problem != nil {
			t.Fatalf("scan problem: %v", problem)
		}
		if len(tokens) < 6 || tokens[2].Type != STRING || tokens[2].Value != "q'\xff\xff'" {
			t.Errorf("dbms=oracle input=%q: scanOracleQuotedString over-advanced; got %d tokens: %+v", input, len(tokens), tokens)
		}
	})

	t.Run("UnicodeFunctionRecognition", func(t *testing.T) {
		for _, dbms := range allDBMS {
			tok := New("世界(1)", WithDBMS(dbms)).Scan()
			if tok.Type != FUNCTION || tok.Value != "世界" {
				t.Errorf("dbms=%s input=%q: got {%v %q}, want {FUNCTION \"世界\"}", dbmsLabel(dbms), "世界(1)", tok.Type, tok.Value)
			}
		}
	})

	t.Run("HasQuotesFlagHygiene", func(t *testing.T) {
		samples := []struct {
			dbms  DBMSType
			input string
		}{
			{DBMSPostgres, `SELECT "a" FROM users`},
			{DBMSMySQL, "SELECT `a` FROM users"},
			{DBMSSQLServer, `SELECT [a] FROM users`},
		}
		for _, tc := range samples {
			tokens, _, problem := scanAll(tc.input, tc.dbms)
			if problem != nil {
				t.Fatalf("unexpected scan problem on %q: %v", tc.input, problem)
			}
			for i, tok := range tokens {
				if tok.Type != QUOTED_IDENT && tok.hasQuotes {
					t.Errorf("dbms=%s input=%q: token[%d] {%v %q} leaked hasQuotes=true", dbmsLabel(tc.dbms), tc.input, i, tok.Type, tok.Value)
					break
				}
			}
		}
	})
}

type normControlState struct {
	readFirst          bool
	inLeadParen        bool
	foundLeadParen     bool
	standaloneParen    bool
	hasCmdInLead       bool
	parenDepth         uint8
	hasPendingAlias    bool
	aliasParenDepth    uint8
	inCast             bool
	groupable          bool
	skippedComma       bool
	skippedPlaceholder bool
	hasColon           bool
	beforeColonType    TokenType
	inTableList        bool
	lastTokType        TokenType
	lastTokClass       uint8
}

func classifyTokenValue(v string) uint8 {
	switch strings.ToUpper(v) {
	case "":
		return 0
	case "(":
		return 1
	case ")":
		return 2
	case "[":
		return 3
	case "]":
		return 4
	case ",":
		return 5
	case ";":
		return 6
	case "?":
		return 7
	case "CAST":
		return 8
	case "MATERIALIZED":
		return 9
	case "+":
		return 10
	case ":":
		return 11
	default:
		return 12
	}
}

func capUint8(n int, limit uint8) uint8 {
	if n < 0 {
		return 0
	}
	if n > int(limit) {
		return limit
	}
	return uint8(n)
}

func runNormalizerAndExtractState(sql string, obf *Obfuscator, norm *Normalizer) (string, *StatementMetadata, normControlState, error) {
	lexer := New(sql)
	var b strings.Builder
	b.Grow(len(sql))
	meta := &metadataSet{
		tablesSet:     map[string]struct{}{},
		commentsSet:   map[string]struct{}{},
		commandsSet:   map[string]struct{}{},
		proceduresSet: map[string]struct{}{},
	}
	stmtMeta := &StatementMetadata{
		Tables:     []string{},
		Comments:   []string{},
		Commands:   []string{},
		Procedures: []string{},
	}

	var gp groupablePlaceholder
	var hs headState
	var cc colonContext
	var ctes map[string]bool
	var inTableList bool
	var inCTEList bool
	var cteParenDepth int
	var lastValueToken *LastValueToken
	var ec extractContext

	for {
		token := lexer.Scan()
		obf.ObfuscateTokenValue(token, lastValueToken)
		ec.maybeReplaceExtractField(token)
		ec.update(token)
		if norm.shouldCollectMetadata() {
			norm.collectMetadata(token, lastValueToken, meta, stmtMeta, &ctes, &inTableList, &inCTEList, &cteParenDepth)
		}
		if token.Type == EOF {
			st := normControlState{
				readFirst:       hs.readFirstNonSpaceNonComment,
				inLeadParen:     hs.inLeadingParenthesesExpression,
				foundLeadParen:  hs.foundLeadingExpressionInParentheses,
				standaloneParen: hs.standaloneExpressionInParentheses,
				hasCmdInLead:    hs.hasCommandInLeadingParentheses,
				parenDepth:      capUint8(hs.parenthesesDepth, 3),
				hasPendingAlias: hs.pendingAlias != "",
				aliasParenDepth: capUint8(hs.aliasParenDepth, 3),
				inCast:             hs.inCastParens(),
				groupable:          gp.groupable,
				skippedComma:       gp.skippedComma,
				skippedPlaceholder: gp.skippedPlaceholder,
				hasColon:           cc.hasColon,
				beforeColonType: cc.tokenTypeBeforeColon,
				inTableList:     inTableList,
			}
			if lastValueToken != nil {
				st.lastTokType = lastValueToken.Type
				st.lastTokClass = classifyTokenValue(lastValueToken.Value)
			}
			norm.normalizeSQL(token, lastValueToken, &b, &gp, &hs, &cc)
			stmtMeta.Size = meta.size
			return norm.trimNormalizedSQL(b.String()), stmtMeta, st, nil
		}
		norm.normalizeSQL(token, lastValueToken, &b, &gp, &hs, &cc)
		if isValueToken(token) {
			lastValueToken = token.getLastValueToken()
		}
	}
}

func TestFormalVerifyNormalizerBFSModelCheck(t *testing.T) {
	t.Run("BFSReachableStateSpace", func(t *testing.T) {
		vocab := []string{"(", ")", ",", ";", "SELECT", "AS", "CAST", `"MATERIALIZED"`, "1", "a", "+"}
		obf := NewObfuscator()
		normNoMeta := NewNormalizer(WithKeepSQLAlias(false))
		normAllMeta := NewNormalizer(
			WithKeepSQLAlias(false),
			WithCollectTables(true),
			WithCollectCommands(true),
			WithCollectComments(true),
			WithCollectProcedures(true),
		)

		type bfsStateKey struct {
			noMeta  normControlState
			allMeta normControlState
			outTail byte
		}
		lastNonSpace := func(s string) byte {
			for i := len(s) - 1; i >= 0; i-- {
				if s[i] != ' ' {
					return s[i]
				}
			}
			return 0
		}

		const maxDepth = 10
		const maxStates = 15000

		type node struct {
			seq []string
		}
		visited := make(map[bfsStateKey]struct{}, maxStates)
		queue := make([]node, 0, maxStates)
		queue = append(queue, node{seq: nil})

		var (
			transitionsChecked int
			maxDepthReached    int
			metaImpurityCount  int
			metaImpurityEx     string
			metaSizeCount      int
			metaSizeEx         string
			strayCommaCount    int
			strayCommaEx       string
			danglingCommaCount int
			danglingCommaEx    string
			mergedArgCount     int
			mergedArgEx        string
		)

		for head := 0; head < len(queue) && len(visited) < maxStates; head++ {
			cur := queue[head]
			if len(cur.seq) >= maxDepth {
				continue
			}
			for _, tok := range vocab {
				nextSeq := make([]string, len(cur.seq)+1)
				copy(nextSeq, cur.seq)
				nextSeq[len(cur.seq)] = tok
				if len(nextSeq) > maxDepthReached {
					maxDepthReached = len(nextSeq)
				}
				transitionsChecked++

				sql := strings.Join(nextSeq, " ")
				gotNoMeta, _, stNoMeta, err1 := runNormalizerAndExtractState(sql, obf, normNoMeta)
				gotAllMeta, meta, stAllMeta, err2 := runNormalizerAndExtractState(sql, obf, normAllMeta)
				if err1 != nil || err2 != nil {
					t.Fatalf("unexpected error on %q: %v %v", sql, err1, err2)
				}

				if gotNoMeta != gotAllMeta {
					metaImpurityCount++
					if metaImpurityEx == "" {
						metaImpurityEx = fmt.Sprintf("depth=%d input=%q: withoutMeta=%q vs withMeta=%q", len(nextSeq), sql, gotNoMeta, gotAllMeta)
					}
				}

				if err := checkMetadataAccounting(meta); err != nil {
					metaSizeCount++
					if metaSizeEx == "" {
						metaSizeEx = fmt.Sprintf("depth=%d input=%q: %v", len(nextSeq), sql, err)
					}
				}

				if !hasTopLevelComma(nextSeq) && strings.HasPrefix(gotNoMeta, ",") {
					strayCommaCount++
					if strayCommaEx == "" {
						strayCommaEx = fmt.Sprintf("depth=%d input=%q -> output=%q", len(nextSeq), sql, gotNoMeta)
					}
				}

				if !strings.Contains(sql, ", )") && !strings.Contains(sql, "AS )") && !strings.Contains(sql, ", AS") && strings.Contains(gotNoMeta, ", )") {
					danglingCommaCount++
					if danglingCommaEx == "" {
						danglingCommaEx = fmt.Sprintf("depth=%d input=%q -> output=%q", len(nextSeq), sql, gotNoMeta)
					}
				}

				if strings.Contains(sql, ", 1 + 1") && !strings.Contains(gotNoMeta, ",") && strings.Contains(gotNoMeta, "? + ?") {
					mergedArgCount++
					if mergedArgEx == "" {
						mergedArgEx = fmt.Sprintf("depth=%d input=%q -> output=%q", len(nextSeq), sql, gotNoMeta)
					}
				}

				key := bfsStateKey{
					noMeta:  stNoMeta,
					allMeta: stAllMeta,
					outTail: lastNonSpace(gotNoMeta),
				}
				if _, seen := visited[key]; !seen {
					visited[key] = struct{}{}
					queue = append(queue, node{seq: nextSeq})
				}
			}
		}

		t.Logf("BFS explored %d unique normalizer control states across %d transitions (max depth %d)",
			len(visited), transitionsChecked, maxDepthReached)

		if metaImpurityCount > 0 {
			t.Errorf("BFS metadata-collection purity violated %d times; shortest counterexample: %s", metaImpurityCount, metaImpurityEx)
		}
		if metaSizeCount > 0 {
			t.Errorf("BFS metadata accounting violated %d times; shortest counterexample: %s", metaSizeCount, metaSizeEx)
		}
		if strayCommaCount > 0 {
			t.Errorf("BFS buffer routing violated %d times; shortest counterexample: %s", strayCommaCount, strayCommaEx)
		}
		if danglingCommaCount > 0 {
			t.Errorf("BFS placeholder grouping invented ', )' %d times; shortest counterexample: %s", danglingCommaCount, danglingCommaEx)
		}
		if mergedArgCount > 0 {
			t.Errorf("BFS placeholder grouping merged separate args %d times; shortest counterexample: %s", mergedArgCount, mergedArgEx)
		}
	})

	t.Run("DollarQuotedFuncPropagatesDBMS", func(t *testing.T) {
		norm := NewNormalizer()
		cases := []struct {
			name string
			dbms DBMSType
			body string
		}{
			{
				name: "postgres_escape_backslash_with_comment",
				dbms: DBMSPostgres,
				body: `SELECT * FROM t WHERE x LIKE '%a%' ESCAPE '\' /*cmt*/ AND y = 'v'`,
			},
			{
				name: "mysql_spaced_qualified_ident",
				dbms: DBMSMySQL,
				body: "SELECT * FROM `db` . `tbl` WHERE id = 1",
			},
		}
		for _, tc := range cases {
			innerWant, _, err := norm.Normalize(tc.body, WithDBMS(tc.dbms))
			if err != nil {
				t.Fatalf("%s: inner normalize err: %v", tc.name, err)
			}
			wrapped := "SELECT $func$" + tc.body + "$func$"
			got, _, err := norm.Normalize(wrapped, WithDBMS(tc.dbms))
			if err != nil {
				t.Fatalf("%s: wrapped normalize err: %v", tc.name, err)
			}
			want := "SELECT $func$" + innerWant + "$func$"
			if got != want {
				t.Errorf("%s [dbms=%s]: wrapped=%q -> got=%q, want=%q", tc.name, dbmsLabel(tc.dbms), wrapped, got, want)
			}
		}
	})

	t.Run("CastParensDepth64Boundary", func(t *testing.T) {
		norm := NewNormalizer(WithKeepSQLAlias(false))
		for _, innerDepth := range []int{61, 62, 63, 64, 65, 70} {
			inner := strings.Repeat("(", innerDepth) + "x AS alias" + strings.Repeat(")", innerDepth)
			q := fmt.Sprintf("SELECT CAST(%s AS integer) AS outer_alias FROM t", inner)
			got, _, err := norm.Normalize(q)
			if err != nil {
				t.Fatalf("innerDepth=%d err: %v", innerDepth, err)
			}
			if !strings.Contains(got, "AS integer") {
				t.Errorf("innerDepth=%d: outer CAST lost 'AS integer' after crossing depth 64: %q", innerDepth, got)
			}
			if strings.Contains(got, "outer_alias") || strings.Contains(got, "alias") {
				t.Errorf("innerDepth=%d: alias was not stripped outside CAST: %q", innerDepth, got)
			}
		}

		q63 := "SELECT " + strings.Repeat("(", 62) + "CAST(x AS integer)" + strings.Repeat(")", 62)
		got63, _, err := norm.Normalize(q63)
		if err != nil {
			t.Fatalf("depth 63 err: %v", err)
		}
		if !strings.Contains(got63, "AS integer") {
			t.Errorf("CAST at depth 63 lost 'AS integer': %q", got63)
		}
	})
}

func hasTopLevelComma(seq []string) bool {
	depth := 0
	for _, tok := range seq {
		switch tok {
		case "(":
			depth++
		case ")":
			if depth > 0 {
				depth--
			}
		case ",":
			if depth == 0 {
				return true
			}
		}
	}
	return false
}

func checkMetadataAccounting(meta *StatementMetadata) error {
	if meta == nil {
		return fmt.Errorf("nil metadata")
	}
	checkSlice := func(name string, xs []string) (int, error) {
		seen := make(map[string]struct{}, len(xs))
		sum := 0
		for _, s := range xs {
			if _, dup := seen[s]; dup {
				return 0, fmt.Errorf("duplicate entry %q in %s", s, name)
			}
			seen[s] = struct{}{}
			sum += len(s)
		}
		return sum, nil
	}
	total := 0
	for _, entry := range []struct {
		name string
		xs   []string
	}{
		{"Tables", meta.Tables},
		{"Comments", meta.Comments},
		{"Commands", meta.Commands},
		{"Procedures", meta.Procedures},
	} {
		n, err := checkSlice(entry.name, entry.xs)
		if err != nil {
			return err
		}
		total += n
	}
	if meta.Size != total {
		return fmt.Errorf("Size=%d != sum(%d) for %+v", meta.Size, total, *meta)
	}
	return nil
}

func TestFormalVerifyEveryOffsetTruncation(t *testing.T) {
	type truncCase struct {
		name   string
		dbms   DBMSType
		query  string
		secret string
	}

	cases := []truncCase{
		{"pg_string", DBMSPostgres, `SELECT * FROM users WHERE pw = 'TOPSECRET99' AND id = 987654`, "TOPSECRET99"},
		{"pg_doubled_quote", DBMSPostgres, `SELECT * FROM users WHERE note = 'Bob''s TOPSECRET99'`, "TOPSECRET99"},
		{"pg_escape_string", DBMSPostgres, `SELECT * FROM users WHERE note = E'Bob\'s TOPSECRET99'`, "TOPSECRET99"},
		{"pg_dollar_empty", DBMSPostgres, `SELECT * FROM users WHERE body = $$TOPSECRET99$$`, "TOPSECRET99"},
		{"pg_dollar_tag", DBMSPostgres, `SELECT * FROM users WHERE body = $tag$TOPSECRET99$tag$`, "TOPSECRET99"},
		{"pg_dollar_unicode_tag", DBMSPostgres, `SELECT * FROM users WHERE body = $é$TOPSECRET99$é$`, "TOPSECRET99"},
		{"pg_dollar_func", DBMSPostgres, `SELECT $func$SELECT * FROM t WHERE pw = 'TOPSECRET99'$func$`, "TOPSECRET99"},
		{"pg_hex_num", DBMSPostgres, `SELECT * FROM users WHERE mask = 0xDEADBEEF`, "DEADBEEF"},
		{"pg_bin_num", DBMSPostgres, `SELECT * FROM users WHERE bits = 0b1011010110`, "10110101"},
		{"pg_oct_num", DBMSPostgres, `SELECT * FROM users WHERE perm = 0o7654321`, "7654321"},
		{"mysql_double_quote", DBMSMySQL, `SELECT * FROM users WHERE pw = "TOPSECRET99"`, "TOPSECRET99"},
		{"mysql_backslash_escape", DBMSMySQL, `SELECT * FROM users WHERE pw = 'a\'TOPSECRET99'`, "TOPSECRET99"},
		{"mysql_hash_comment_then_secret", DBMSMySQL, "SELECT * FROM users # cmt\nWHERE pw = 'TOPSECRET99'", "TOPSECRET99"},
		{"mssql_bracket_and_escape", DBMSSQLServer, `SELECT [pw] FROM [dbo].[users] WHERE col LIKE '%a%' ESCAPE '\' AND pw = 'TOPSECRET99'`, "TOPSECRET99"},
		{"oracle_alt_quote_bracket", DBMSOracle, `SELECT * FROM users WHERE pw = q'[it's TOPSECRET99]'`, "TOPSECRET99"},
		{"oracle_alt_quote_brace", DBMSOracle, `SELECT * FROM users WHERE pw = nq'{a'b TOPSECRET99}'`, "TOPSECRET99"},
		{"db2_backslash_literal", DBMSDB2, `SELECT * FROM users WHERE a = '\' AND pw = 'TOPSECRET99'`, "TOPSECRET99"},
		{"snowflake_stage_and_secret", DBMSSnowflake, `COPY INTO db.sch.tbl FROM @db.sch.stg/path/ WHERE key = 'TOPSECRET99'`, "TOPSECRET99"},
		{"leading_paren_cte_union", DBMSPostgres, `(WITH c AS MATERIALIZED (SELECT CAST(1 AS int), 'TOPSECRET99') SELECT * FROM c) UNION (SELECT 1, 'TOPSECRET99')`, "TOPSECRET99"},
	}

	obf := NewObfuscator(WithDollarQuotedFunc(true))
	norm := NewNormalizer(
		WithCollectTables(true),
		WithCollectCommands(true),
		WithCollectComments(true),
		WithCollectProcedures(true),
	)

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			secretIdx := strings.Index(tc.query, tc.secret)
			if secretIdx < 0 {
				t.Fatalf("secret %q not found in query", tc.secret)
			}
			var failures []string
			for k := 1; k <= len(tc.query); k++ {
				prefix := tc.query[:k]
				tokens, cursor, problem := scanAll(prefix, tc.dbms)
				if problem != nil {
					failures = append(failures, fmt.Sprintf("cut=%d %q: lexer problem %v", k, prefix, problem))
					break
				}
				if cursor != len(prefix) {
					failures = append(failures, fmt.Sprintf("cut=%d %q: cursor=%d != len=%d", k, prefix, cursor, len(prefix)))
					break
				}
				if err := checkLosslessPartition(prefix, tc.dbms, tokens); err != nil {
					failures = append(failures, fmt.Sprintf("cut=%d %q: %v", k, prefix, err))
					break
				}

				gotObf := obf.Obfuscate(prefix, WithDBMS(tc.dbms))
				gotNorm, meta, err := ObfuscateAndNormalize(prefix, obf, norm, WithDBMS(tc.dbms))
				if err != nil {
					failures = append(failures, fmt.Sprintf("cut=%d %q: ObfuscateAndNormalize err=%v", k, prefix, err))
					break
				}
				if err := checkMetadataAccounting(meta); err != nil {
					failures = append(failures, fmt.Sprintf("cut=%d %q: metadata err=%v", k, prefix, err))
					break
				}

				if k >= secretIdx+4 {
					leakLen := min(k-secretIdx, len(tc.secret))
					secretPrefix := tc.secret[:leakLen]
					if strings.Contains(gotObf, secretPrefix) {
						failures = append(failures, fmt.Sprintf("cut=%d Obfuscate leaked %q: input=%q -> got=%q", k, secretPrefix, prefix, gotObf))
						break
					}
					if strings.Contains(gotNorm, secretPrefix) {
						failures = append(failures, fmt.Sprintf("cut=%d ObfuscateAndNormalize leaked %q: input=%q -> got=%q", k, secretPrefix, prefix, gotNorm))
						break
					}
				}
			}
			if len(failures) > 0 {
				t.Errorf("%s failed:\n  %s", tc.name, strings.Join(failures, "\n  "))
			}
		})
	}
}

func TestFormalVerifyIdempotenceAndEquivalence(t *testing.T) {
	queries := []string{
		`SELECT * FROM users WHERE id = 1 AND name = 'alice'`,
		`SELECT a AS "col1" FROM t`,
		`SELECT a AS "col 1" FROM t`,
		`SELECT EXTRACT(epoch FROM created_at) FROM events`,
		`SELECT CAST(x AS integer) AS y FROM t`,
		`WITH c AS MATERIALIZED (SELECT 1 AS v) SELECT * FROM c`,
		`SELECT x IS TRUE, y IS NOT FALSE, z IS NULL, w IS DISTINCT FROM TRUE FROM t`,
		`SELECT data::jsonb -> 'key' FROM t WHERE id IN (1, 2, 3)`,
		`SELECT data->'a'->>'b' FROM orders`,
		`INSERT INTO shipments (status) VALUES ('pending'::shipment_status)`,
		`SELECT * FROM dynamic_query('SELECT * FROM users WHERE id = 1') AS t(id integer, name text)`,
		`SELECT $func$SELECT * FROM t WHERE id = 1$func$ FROM users`,
		`SELECT * FROM "public"."users123" WHERE id = 1`,
		`SELECT * FROM [dbo].[users123] WHERE id = 1`,
		"SELECT * FROM `db` . `users123` WHERE id = 1",
		`SELECT * FROM t WHERE id = :p1 AND x = @p2`,
	}

	type optCombo struct {
		name                    string
		replaceDigits           bool
		keepSQLAlias            bool
		keepIdentifierQuotation bool
		keepISPredicate         bool
		removeSpaceParens       bool
		dollarQuotedFunc        bool
	}
	combos := []optCombo{
		{name: "defaults"},
		{name: "replace_digits_keep_alias", replaceDigits: true, keepSQLAlias: true},
		{name: "replace_digits_strip_alias", replaceDigits: true, keepSQLAlias: false},
		{name: "keep_is_predicate", keepISPredicate: true},
		{name: "remove_space_parens", removeSpaceParens: true},
		{name: "dollar_quoted_func", dollarQuotedFunc: true},
		{name: "keep_quotes_and_digits", replaceDigits: true, keepIdentifierQuotation: true},
	}

	var idempObfFails, idempNormFails, idempBothFails, equivFails []string

	for _, dbms := range allDBMS {
		for _, c := range combos {
			obf := NewObfuscator(
				WithReplaceDigits(c.replaceDigits),
				WithReplaceBoolean(true),
				WithReplaceNull(true),
				WithReplacePositionalParameter(true),
				WithKeepISPredicate(c.keepISPredicate),
				WithDollarQuotedFunc(c.dollarQuotedFunc),
			)
			norm := NewNormalizer(
				WithCollectTables(true),
				WithCollectCommands(true),
				WithKeepSQLAlias(c.keepSQLAlias),
				WithKeepIdentifierQuotation(c.keepIdentifierQuotation),
				WithRemoveSpaceBetweenParentheses(c.removeSpaceParens),
			)
			for _, q := range queries {
				o1 := obf.Obfuscate(q, WithDBMS(dbms))
				o2 := obf.Obfuscate(o1, WithDBMS(dbms))
				if o1 != o2 {
					idempObfFails = append(idempObfFails, fmt.Sprintf("[dbms=%s cfg=%s] q=%q: o1=%q != o2=%q", dbmsLabel(dbms), c.name, q, o1, o2))
				}

				n1, _, err := norm.Normalize(q, WithDBMS(dbms))
				if err != nil {
					t.Fatalf("Normalize err: %v", err)
				}
				n2, _, err := norm.Normalize(n1, WithDBMS(dbms))
				if err != nil {
					t.Fatalf("Normalize(2) err: %v", err)
				}
				if n1 != n2 {
					idempNormFails = append(idempNormFails, fmt.Sprintf("[dbms=%s cfg=%s] q=%q: n1=%q != n2=%q", dbmsLabel(dbms), c.name, q, n1, n2))
				}

				on1, _, err := ObfuscateAndNormalize(q, obf, norm, WithDBMS(dbms))
				if err != nil {
					t.Fatalf("ObfuscateAndNormalize err: %v", err)
				}
				on2, _, err := ObfuscateAndNormalize(on1, obf, norm, WithDBMS(dbms))
				if err != nil {
					t.Fatalf("ObfuscateAndNormalize(2) err: %v", err)
				}
				if on1 != on2 {
					idempBothFails = append(idempBothFails, fmt.Sprintf("[dbms=%s cfg=%s] q=%q: on1=%q != on2=%q", dbmsLabel(dbms), c.name, q, on1, on2))
				}

				twoPass, _, err := norm.Normalize(o1, WithDBMS(dbms))
				if err != nil {
					t.Fatalf("twoPass err: %v", err)
				}
				if on1 != twoPass {
					equivFails = append(equivFails, fmt.Sprintf("[dbms=%s cfg=%s] q=%q: singlePass=%q != twoPass=%q", dbmsLabel(dbms), c.name, q, on1, twoPass))
				}
			}
		}
	}

	if len(idempObfFails) > 0 {
		t.Errorf("Obfuscate idempotence failed (%d cases, showing up to 5):\n  %s", len(idempObfFails), strings.Join(idempObfFails[:min(5, len(idempObfFails))], "\n  "))
	}
	if len(idempNormFails) > 0 {
		t.Errorf("Normalize idempotence failed (%d cases, showing up to 5):\n  %s", len(idempNormFails), strings.Join(idempNormFails[:min(5, len(idempNormFails))], "\n  "))
	}
	if len(idempBothFails) > 0 {
		t.Errorf("ObfuscateAndNormalize idempotence failed (%d cases, showing up to 5):\n  %s", len(idempBothFails), strings.Join(idempBothFails[:min(5, len(idempBothFails))], "\n  "))
	}
	if len(equivFails) > 0 {
		t.Errorf("Single-pass vs two-pass equivalence failed (%d cases, showing up to 5):\n  %s", len(equivFails), strings.Join(equivFails[:min(5, len(equivFails))], "\n  "))
	}
}

func TestFormalVerifyOperatorBoundaries(t *testing.T) {
	ops := []string{"=", ">", "<", ">=", "<=", "!=", "<>", "+", "-"}
	operands := []struct {
		name     string
		sql      string
		dialects []DBMSType
	}{
		{"at_bind", "@p1", []DBMSType{"", DBMSPostgres, DBMSMySQL, DBMSSQLServer, DBMSOracle, DBMSDB2}},
		{"colon_bind", ":p1", []DBMSType{DBMSOracle}},
		{"pos_param", "$1", nil},
		{"placeholder", "?", nil},
		{"neg_num", "-42", nil},
	}

	obf := NewObfuscator(
		WithReplaceBindParameter(true),
		WithReplacePositionalParameter(true),
	)
	norm := NewNormalizer()

	var failures []string
	for _, dbms := range allDBMS {
		for _, op := range ops {
			for _, rhs := range operands {
				if len(rhs.dialects) > 0 {
					ok := false
					for _, d := range rhs.dialects {
						if d == dbms {
							ok = true
						}
					}
					if !ok {
						continue
					}
				}
				if op == "-" && rhs.name == "neg_num" {
					continue
				}
				if op == "<" && rhs.name == "at_bind" {
					continue
				}
				spaced := fmt.Sprintf("SELECT * FROM t WHERE a %s %s", op, rhs.sql)
				compact := fmt.Sprintf("SELECT * FROM t WHERE a%s%s", op, rhs.sql)
				gotSpaced, _, err1 := ObfuscateAndNormalize(spaced, obf, norm, WithDBMS(dbms))
				gotCompact, _, err2 := ObfuscateAndNormalize(compact, obf, norm, WithDBMS(dbms))
				if err1 != nil || err2 != nil {
					t.Fatalf("unexpected err: %v %v", err1, err2)
				}
				if gotSpaced != gotCompact {
					failures = append(failures, fmt.Sprintf("[dbms=%s op=%s rhs=%s]: spaced=%q -> %q vs compact=%q -> %q",
						dbmsLabel(dbms), op, rhs.name, spaced, gotSpaced, compact, gotCompact))
				}
			}
		}
	}
	if len(failures) > 0 {
		t.Errorf("%d operator-boundary spacing divergences (showing up to 10):\n  %s",
			len(failures), strings.Join(failures[:min(10, len(failures))], "\n  "))
	}
}

func TestFormalVerifyBackingArrayNonPinning(t *testing.T) {
	pad := "/*" + strings.Repeat("x", 64*1024) + "*/ "
	templates := []struct {
		name string
		sql  string
	}{
		{"plain_select", `SELECT * FROM users WHERE id = 1`},
		{"quoted_ident", `SELECT "col" FROM "public"."users" WHERE id = 1`},
		{"incomplete_string", `SELECT * FROM users WHERE name = 'unterminated`},
		{"unclosed_comment", `SELECT * FROM users /* unterminated`},
		{"unclosed_quoted_ident", `SELECT * FROM "unterminated`},
		{"dollar_quoted_func", `SELECT $func$SELECT * FROM inner_t WHERE id = 1$func$ FROM outer_t`},
		{"procedure_and_comments", `/* cmt1 */ CREATE PROCEDURE my_proc AS SELECT * FROM tbl -- cmt2`},
		{"mysql_backtick_spaced", "SELECT * FROM `db` . `tbl` WHERE name = \"v\""},
		{"mssql_bracket", `SELECT [col] FROM [dbo].[tbl] WHERE id = @p1`},
		{"oracle_alt_quote", `SELECT * FROM tbl WHERE s = q'[it's]' AND id = :p1`},
	}

	obf := NewObfuscator(WithDollarQuotedFunc(true), WithReplaceDigits(true))
	norm := NewNormalizer(
		WithCollectTables(true),
		WithCollectCommands(true),
		WithCollectComments(true),
		WithCollectProcedures(true),
	)

	checkMetaNoPin := func(t *testing.T, label, input string, meta *StatementMetadata) {
		t.Helper()
		for _, s := range meta.Tables {
			if stringSharesMemory(s, input) {
				t.Errorf("%s: Table %q pins input backing array", label, s)
			}
		}
		for _, s := range meta.Commands {
			if stringSharesMemory(s, input) {
				t.Errorf("%s: Command %q pins input backing array", label, s)
			}
		}
		for _, s := range meta.Comments {
			if stringSharesMemory(s, input) {
				t.Errorf("%s: Comment (len=%d) pins input backing array", label, len(s))
			}
		}
		for _, s := range meta.Procedures {
			if stringSharesMemory(s, input) {
				t.Errorf("%s: Procedure %q pins input backing array", label, s)
			}
		}
	}

	for _, tc := range templates {
		for _, dbms := range allDBMS {
			input := pad + tc.sql
			label := fmt.Sprintf("%s/%s", tc.name, dbmsLabel(dbms))

			oOut := obf.Obfuscate(input, WithDBMS(dbms))
			if stringSharesMemory(oOut, input) {
				t.Errorf("%s: Obfuscate output pins input backing array", label)
			}

			nOut, nMeta, err := norm.Normalize(input, WithDBMS(dbms))
			if err != nil {
				t.Fatalf("%s: Normalize err: %v", label, err)
			}
			if stringSharesMemory(nOut, input) {
				t.Errorf("%s: Normalize output pins input backing array", label)
			}
			checkMetaNoPin(t, label+"/Normalize", input, nMeta)

			onOut, onMeta, err := ObfuscateAndNormalize(input, obf, norm, WithDBMS(dbms))
			if err != nil {
				t.Fatalf("%s: ObfuscateAndNormalize err: %v", label, err)
			}
			if stringSharesMemory(onOut, input) {
				t.Errorf("%s: ObfuscateAndNormalize output pins input backing array", label)
			}
			checkMetaNoPin(t, label+"/ObfuscateAndNormalize", input, onMeta)
		}
	}
}

func TestFormalVerifyConcurrencyAndConsumerContracts(t *testing.T) {
	t.Run("ConcurrentSharedObfuscatorAndNormalizer", func(t *testing.T) {
		obf := NewObfuscator(
			WithReplaceDigits(true),
			WithReplaceBoolean(true),
			WithReplaceNull(true),
			WithReplacePositionalParameter(true),
			WithKeepISPredicate(true),
			WithDollarQuotedFunc(true),
		)
		norm := NewNormalizer(
			WithCollectTables(true),
			WithCollectCommands(true),
			WithCollectComments(true),
			WithCollectProcedures(true),
		)
		queries := []string{
			`SELECT * FROM users123 WHERE id = 1 AND active IS TRUE AND name = 'alice'`,
			`/*dd='1'*/ WITH c AS MATERIALIZED (SELECT CAST(x AS int) FROM t) SELECT * FROM c`,
			`SELECT $func$SELECT * FROM t WHERE a = 'x'$func$, EXTRACT(epoch FROM ts) FROM events`,
			`SELECT [a] FROM [dbo].[tbl] WHERE id = @p1`,
			"SELECT * FROM `db` . `tbl` WHERE s = \"val\"",
			`SELECT * FROM tbl WHERE s = q'[it's]' AND id = :p1`,
		}

		type ref struct {
			obf, norm, both string
		}
		refs := make([][]ref, len(allDBMS))
		for di, dbms := range allDBMS {
			refs[di] = make([]ref, len(queries))
			for qi, q := range queries {
				o := obf.Obfuscate(q, WithDBMS(dbms))
				n, _, err1 := norm.Normalize(q, WithDBMS(dbms))
				on, _, err2 := ObfuscateAndNormalize(q, obf, norm, WithDBMS(dbms))
				if err1 != nil || err2 != nil {
					t.Fatalf("ref err: %v %v", err1, err2)
				}
				refs[di][qi] = ref{o, n, on}
			}
		}

		var wg sync.WaitGroup
		errCh := make(chan string, 16)
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func(id int) {
				defer wg.Done()
				for iter := 0; iter < 50; iter++ {
					di := (id + iter) % len(allDBMS)
					qi := (id*3 + iter) % len(queries)
					dbms := allDBMS[di]
					q := queries[qi]
					want := refs[di][qi]
					if got := obf.Obfuscate(q, WithDBMS(dbms)); got != want.obf {
						select {
						case errCh <- fmt.Sprintf("Obfuscate race mismatch: got %q want %q", got, want.obf):
						default:
						}
						return
					}
					if got, _, err := norm.Normalize(q, WithDBMS(dbms)); err != nil || got != want.norm {
						select {
						case errCh <- fmt.Sprintf("Normalize race mismatch: got %q err=%v want %q", got, err, want.norm):
						default:
						}
						return
					}
					if got, _, err := ObfuscateAndNormalize(q, obf, norm, WithDBMS(dbms)); err != nil || got != want.both {
						select {
						case errCh <- fmt.Sprintf("ObfuscateAndNormalize race mismatch: got %q err=%v want %q", got, err, want.both):
						default:
						}
						return
					}
				}
			}(g)
		}
		wg.Wait()
		close(errCh)
		for msg := range errCh {
			t.Error(msg)
		}
	})

	t.Run("OTelRedactionToDatadogAgentComposition", func(t *testing.T) {
		otelObf := NewObfuscator(
			WithReplaceDigits(true),
			WithDollarQuotedFunc(true),
		)
		ddObf := NewObfuscator(
			WithReplaceDigits(true),
			WithDollarQuotedFunc(true),
			WithReplaceBoolean(true),
			WithReplaceNull(true),
			WithReplacePositionalParameter(true),
		)
		ddNorm := NewNormalizer(
			WithCollectTables(true),
			WithCollectCommands(true),
			WithCollectComments(true),
			WithKeepSQLAlias(false),
		)

		queries := []string{
			`SELECT * FROM users123 WHERE id = 42 AND name = 'alice' AND active = TRUE`,
			`SELECT a AS "col1" FROM t WHERE x IN (1, 2, 3)`,
			`SELECT EXTRACT(epoch FROM created_at) FROM events WHERE id = 7`,
			`SELECT CAST(x AS integer) AS y FROM orders_2026 WHERE total > 100.50`,
			`SELECT $func$SELECT * FROM tbl WHERE id = 1$func$ FROM users`,
		}
		var fails []string
		for _, dbms := range allDBMS {
			for _, q := range queries {
				direct, _, err1 := ObfuscateAndNormalize(q, ddObf, ddNorm, WithDBMS(dbms))
				otelStep := otelObf.Obfuscate(q, WithDBMS(dbms))
				twoHop, _, err2 := ObfuscateAndNormalize(otelStep, ddObf, ddNorm, WithDBMS(dbms))
				if err1 != nil || err2 != nil {
					t.Fatalf("err: %v %v", err1, err2)
				}
				if direct != twoHop {
					fails = append(fails, fmt.Sprintf("[dbms=%s] q=%q: direct=%q != OTel->DD=%q (otel=%q)",
						dbmsLabel(dbms), q, direct, twoHop, otelStep))
				}
			}
		}
		if len(fails) > 0 {
			t.Errorf("OTel -> Datadog multi-hop signature drift (%d cases, showing up to 5):\n  %s",
				len(fails), strings.Join(fails[:min(5, len(fails))], "\n  "))
		}
	})

	t.Run("DatadogUSM_SizeImpliesNonEmptyTables", func(t *testing.T) {
		usmNorm := NewNormalizer(WithCollectTables(true))
		samples := []string{
			`SELECT * FROM users WHERE id = 1`,
			`SELECT 1`,
			`WITH c AS (SELECT 1) SELECT * FROM c`,
			`INSERT INTO orders VALUES (1, 'a')`,
			`UPDATE accounts SET bal = 0 WHERE id = 1`,
			`DELETE FROM sessions WHERE expired = TRUE`,
			`SELECT * FROM "public"."users" JOIN orders ON users.id = orders.uid`,
			`/* comment */ SELECT * FROM ""`,
		}
		for _, q := range samples {
			for k := 1; k <= len(q); k++ {
				prefix := q[:k]
				_, meta, err := usmNorm.Normalize(prefix, WithDBMS(DBMSPostgres))
				if err != nil {
					continue
				}
				if meta.Size > 0 && len(meta.Tables) == 0 {
					t.Errorf("USM contract violated on %q: Size=%d > 0 but Tables is empty", prefix, meta.Size)
				}
				if meta.Size == 0 && len(meta.Tables) > 0 {
					t.Errorf("USM contract violated on %q: Size=0 but Tables=%q", prefix, meta.Tables)
				}
			}
		}
	})

	t.Run("PostgresActivityVsStatStatementsConvergence", func(t *testing.T) {
		obf := NewObfuscator(
			WithReplacePositionalParameter(true),
			WithReplaceBoolean(true),
			WithReplaceNull(true),
			WithKeepISPredicate(true),
		)
		norm := NewNormalizer(WithKeepSQLAlias(false))
		pairs := [][2]string{
			{`SELECT * FROM users WHERE id = 42 AND name = 'alice'`, `SELECT * FROM users WHERE id = $1 AND name = $2`},
			{`SELECT EXTRACT(epoch FROM created_at) FROM events`, `SELECT EXTRACT($1 FROM created_at) FROM events`},
			{`SELECT * FROM t WHERE flag IS TRUE AND b IS NOT FALSE AND c IS NULL`, `SELECT * FROM t WHERE flag IS TRUE AND b IS NOT FALSE AND c IS NULL`},
			{`SELECT TRUE IS DISTINCT FROM FALSE`, `SELECT $1 IS DISTINCT FROM $2`},
			{`SELECT * FROM t WHERE x = TRUE AND y = NULL`, `SELECT * FROM t WHERE x = $1 AND y = $2`},
			{`SELECT * FROM t WHERE id IN (1, 2, 3, 4)`, `SELECT * FROM t WHERE id IN ($1, $2)`},
			{`SELECT * FROM t WHERE id = -42`, `SELECT * FROM t WHERE id = $1`},
			{`SELECT * FROM t WHERE id=-42`, `SELECT * FROM t WHERE id = $1`},
			{`SELECT * FROM t WHERE active=TRUE`, `SELECT * FROM t WHERE active = $1`},
			{`SELECT * FROM t WHERE TRUE=active`, `SELECT * FROM t WHERE $1 = active`},
		}
		for _, pair := range pairs {
			raw, _, err1 := ObfuscateAndNormalize(pair[0], obf, norm, WithDBMS(DBMSPostgres))
			stat, _, err2 := ObfuscateAndNormalize(pair[1], obf, norm, WithDBMS(DBMSPostgres))
			if err1 != nil || err2 != nil {
				t.Fatalf("err: %v %v", err1, err2)
			}
			if raw != stat {
				t.Errorf("pg_stat_activity vs pg_stat_statements split:\n  raw =%q -> %q\n  stat=%q -> %q", pair[0], raw, pair[1], stat)
			}
		}
	})
}

func TestFormalVerifyISPredicate(t *testing.T) {
	vocab := []string{"x", "is", "not", "distinct", "true", "false", "null", "/*c*/"}
	obf := NewObfuscator(
		WithReplaceBoolean(true),
		WithReplaceNull(true),
		WithKeepISPredicate(true),
	)
	norm := NewNormalizer()

	oracleObfuscate := func(seq []string) string {
		state := 0
		out := make([]string, len(seq))
		for i, tok := range seq {
			if tok == "/*c*/" {
				out[i] = tok
				continue
			}
			switch tok {
			case "is":
				state = 1
				out[i] = tok
			case "not":
				if state == 1 {
					state = 2
				} else {
					state = 0
				}
				out[i] = tok
			case "true", "false", "null":
				if state == 1 || state == 2 {
					out[i] = strings.ToUpper(tok)
				} else {
					out[i] = "?"
				}
				state = 0
			default:
				state = 0
				out[i] = tok
			}
		}
		return strings.Join(out, " ")
	}

	var failCount int
	var firstFail string
	var rec func(depth, target int, seq []string)
	rec = func(depth, target int, seq []string) {
		if depth == target {
			input := strings.Join(seq, " ")
			wantObf := oracleObfuscate(seq)
			gotObf := obf.Obfuscate(input, WithDBMS(DBMSPostgres))
			if gotObf != wantObf {
				failCount++
				if firstFail == "" {
					firstFail = fmt.Sprintf("Obfuscate(%q): got %q, want %q", input, gotObf, wantObf)
				}
				return
			}
			wantNorm, _, err1 := norm.Normalize(wantObf, WithDBMS(DBMSPostgres))
			gotNorm, _, err2 := ObfuscateAndNormalize(input, obf, norm, WithDBMS(DBMSPostgres))
			if err1 != nil || err2 != nil || gotNorm != wantNorm {
				failCount++
				if firstFail == "" {
					firstFail = fmt.Sprintf("ObfuscateAndNormalize(%q): got %q (err=%v), want %q (err=%v)", input, gotNorm, err2, wantNorm, err1)
				}
			}
			return
		}
		for _, tok := range vocab {
			seq[depth] = tok
			rec(depth+1, target, seq)
		}
	}

	for l := 1; l <= 5; l++ {
		rec(0, l, make([]string, l))
	}
	if failCount > 0 {
		t.Errorf("PostgreSQL IS predicate oracle failed on %d sequences; minimal counterexample: %s", failCount, firstFail)
	}

	obfOff := NewObfuscator(WithReplaceBoolean(true), WithReplaceNull(true), WithKeepISPredicate(false))
	probe := "SELECT x IS TRUE, y IS NOT FALSE, z IS NULL, w IS DISTINCT FROM TRUE"
	for _, dbms := range allDBMS {
		if dbms == DBMSPostgres {
			continue
		}
		if got, want := obf.Obfuscate(probe, WithDBMS(dbms)), obfOff.Obfuscate(probe, WithDBMS(dbms)); got != want {
			t.Errorf("non-PostgreSQL dbms=%s altered by KeepISPredicate: got=%q want=%q", dbmsLabel(dbms), got, want)
		}
	}
}

func TestFormalVerifyRealSQLCorpus(t *testing.T) {
	type corpusEntry struct {
		path  string
		dbms  DBMSType
		input string
	}
	var corpus []corpusEntry

	err := fs.WalkDir(testdata, "testdata", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() || filepath.Ext(path) != ".json" {
			return nil
		}
		parts := strings.Split(path, "/")
		if len(parts) < 3 {
			return nil
		}
		dbms := DBMSType(parts[1])
		raw, err := testdata.ReadFile(path)
		if err != nil {
			return err
		}
		var tc testcase
		if err := json.Unmarshal(raw, &tc); err != nil {
			return fmt.Errorf("unmarshal %s: %w", path, err)
		}
		corpus = append(corpus, corpusEntry{
			path:  path,
			dbms:  dbms,
			input: tc.Input,
		})
		return nil
	})
	if err != nil {
		t.Fatalf("walk testdata: %v", err)
	}
	if len(corpus) == 0 {
		t.Fatal("expected non-empty testdata corpus")
	}
	t.Logf("Loaded %d real-world SQL queries from testdata/", len(corpus))

	checkDelimsBalanced := func(sql string, dbms DBMSType) bool {
		pDepth, bDepth := 0, 0
		lexer := New(sql, WithDBMS(dbms))
		for {
			tok := lexer.Scan()
			if tok.Type == EOF {
				break
			}
			if tok.Type == PUNCTUATION {
				switch tok.Value {
				case "(":
					pDepth++
				case ")":
					pDepth--
					if pDepth < 0 {
						return false
					}
				case "[":
					bDepth++
				case "]":
					bDepth--
					if bDepth < 0 {
						return false
					}
				}
			}
		}
		return pDepth == 0 && bDepth == 0
	}

	obf := NewObfuscator(
		WithDollarQuotedFunc(true),
		WithReplaceDigits(true),
		WithReplacePositionalParameter(true),
		WithReplaceBoolean(true),
		WithReplaceNull(true),
	)
	normAll := NewNormalizer(
		WithCollectTables(true),
		WithCollectCommands(true),
		WithCollectComments(true),
		WithCollectProcedures(true),
		WithKeepSQLAlias(false),
	)
	normNone := NewNormalizer(WithKeepSQLAlias(false))

	var (
		lexFails      []string
		idempObfFails []string
		purityFails   []string
		metaFails     []string
		syntaxFails   []string
		pinFails      []string
		truncFails    []string
	)

	pad := "/*" + strings.Repeat("p", 16*1024) + "*/ "

	for _, entry := range corpus {
		tokens, cursor, problem := scanAll(entry.input, entry.dbms)
		if problem != nil {
			lexFails = append(lexFails, fmt.Sprintf("%s: %v", entry.path, problem))
		} else if cursor != len(entry.input) {
			lexFails = append(lexFails, fmt.Sprintf("%s: cursor=%d != len=%d", entry.path, cursor, len(entry.input)))
		} else if err := checkLosslessPartition(entry.input, entry.dbms, tokens); err != nil {
			lexFails = append(lexFails, fmt.Sprintf("%s: %v", entry.path, err))
		}

		o1 := obf.Obfuscate(entry.input, WithDBMS(entry.dbms))
		o2 := obf.Obfuscate(o1, WithDBMS(entry.dbms))
		if o1 != o2 {
			idempObfFails = append(idempObfFails, fmt.Sprintf("%s:\n    o1=%q\n    o2=%q", entry.path, o1, o2))
		}

		_, nMeta, err1 := normAll.Normalize(entry.input, WithDBMS(entry.dbms))
		if err1 != nil {
			t.Fatalf("%s Normalize err: %v", entry.path, err1)
		}
		if err := checkMetadataAccounting(nMeta); err != nil {
			metaFails = append(metaFails, fmt.Sprintf("%s (Normalize): %v", entry.path, err))
		}

		on1, onMeta, err3 := ObfuscateAndNormalize(entry.input, obf, normAll, WithDBMS(entry.dbms))
		if err3 != nil {
			t.Fatalf("%s ObfuscateAndNormalize err: %v", entry.path, err3)
		}
		if err := checkMetadataAccounting(onMeta); err != nil {
			metaFails = append(metaFails, fmt.Sprintf("%s (ObfuscateAndNormalize): %v", entry.path, err))
		}

		onNoMeta, _, err5 := ObfuscateAndNormalize(entry.input, obf, normNone, WithDBMS(entry.dbms))
		if err5 != nil {
			t.Fatalf("%s ObfuscateAndNormalize(noMeta) err: %v", entry.path, err5)
		}
		if on1 != onNoMeta {
			purityFails = append(purityFails, fmt.Sprintf("%s:\n    withMeta=%q\n    noMeta  =%q", entry.path, on1, onNoMeta))
		}

		if checkDelimsBalanced(entry.input, entry.dbms) && !checkDelimsBalanced(on1, entry.dbms) {
			syntaxFails = append(syntaxFails, fmt.Sprintf("%s broke ()/[] balance: out=%q", entry.path, on1))
		}
		if strings.HasPrefix(on1, ",") ||
			(!strings.Contains(entry.input, ",)") && !strings.Contains(entry.input, ", )") && strings.Contains(on1, ", )")) ||
			(!strings.Contains(entry.input, ",]") && !strings.Contains(entry.input, ", ]") && strings.Contains(on1, ", ]")) {
			syntaxFails = append(syntaxFails, fmt.Sprintf("%s invented broken comma syntax: out=%q", entry.path, on1))
		}

		padded := pad + entry.input
		pOut, pMeta, err7 := ObfuscateAndNormalize(padded, obf, normAll, WithDBMS(entry.dbms))
		if err7 != nil {
			t.Fatalf("%s padded err: %v", entry.path, err7)
		}
		if stringSharesMemory(pOut, padded) {
			pinFails = append(pinFails, fmt.Sprintf("%s: SQL output pins padded input", entry.path))
		}
		for _, s := range pMeta.Tables {
			if stringSharesMemory(s, padded) {
				pinFails = append(pinFails, fmt.Sprintf("%s: Table %q pins padded input", entry.path, s))
				break
			}
		}

		n := len(entry.input)
		for k := 1; k <= n; k++ {
			if k > 96 && k < n-32 && k%17 != 0 {
				continue
			}
			prefix := entry.input[:k]
			tToks, tCur, tProb := scanAll(prefix, entry.dbms)
			if tProb != nil || tCur != len(prefix) || checkLosslessPartition(prefix, entry.dbms, tToks) != nil {
				truncFails = append(truncFails, fmt.Sprintf("%s cut=%d: lexer problem=%v cursor=%d/%d", entry.path, k, tProb, tCur, len(prefix)))
				break
			}
			_, tMeta, tErr := ObfuscateAndNormalize(prefix, obf, normAll, WithDBMS(entry.dbms))
			if tErr != nil {
				truncFails = append(truncFails, fmt.Sprintf("%s cut=%d: err=%v", entry.path, k, tErr))
				break
			}
			if mErr := checkMetadataAccounting(tMeta); mErr != nil {
				truncFails = append(truncFails, fmt.Sprintf("%s cut=%d: %v", entry.path, k, mErr))
				break
			}
		}
	}

	report := func(name string, fails []string) {
		if len(fails) > 0 {
			t.Errorf("%s failed on %d/%d testdata queries (showing up to 5):\n  %s",
				name, len(fails), len(corpus), strings.Join(fails[:min(5, len(fails))], "\n  "))
		}
	}
	report("LexerSoundness", lexFails)
	report("ObfuscateIdempotence", idempObfFails)
	report("MetadataCollectionPurity", purityFails)
	report("MetadataAccounting", metaFails)
	report("WorkingSQLSyntax", syntaxFails)
	report("BackingArrayNonPinning", pinFails)
	report("TruncationSafety", truncFails)
}

func TestFormalVerifyCommentAndKeywordBoundaries(t *testing.T) {
	t.Run("CommentsAlwaysStrippedAndCollected", func(t *testing.T) {
		const secretComment = "CMT_TAG_99"
		type cmtForm struct {
			name     string
			text     string
			dialects []DBMSType
		}
		comments := []cmtForm{
			{name: "multiline", text: "/*" + secretComment + "*/"},
			{name: "singleline_dash", text: "--" + secretComment + "\n"},
			{name: "mysql_hash", text: "#" + secretComment + "\n", dialects: []DBMSType{DBMSMySQL}},
		}
		lefts := []struct {
			name string
			sql  string
		}{
			{"start", ""},
			{"space", "SELECT 1 "},
			{"keyword", "SELECT"},
			{"ident", "SELECT col"},
			{"number", "SELECT 1"},
			{"eq", "SELECT a="},
			{"plus", "SELECT a+"},
			{"gt", "SELECT a>"},
			{"lparen", "SELECT ("},
			{"rparen", "SELECT (a)"},
			{"comma", "SELECT a,"},
			{"string", "SELECT 'a'"},
		}
		norm := NewNormalizer(WithCollectComments(true))
		var failures []string
		for _, dbms := range allDBMS {
			for _, c := range comments {
				if len(c.dialects) > 0 {
					ok := false
					for _, d := range c.dialects {
						if d == dbms {
							ok = true
						}
					}
					if !ok {
						continue
					}
				}
				for _, l := range lefts {
					query := l.sql + c.text + "1"
					if l.name == "start" {
						query = c.text + "SELECT 1"
					} else if l.name == "keyword" {
						query = l.sql + c.text + "* FROM t"
					} else if l.name == "ident" || l.name == "number" || l.name == "rparen" || l.name == "string" {
						query = l.sql + c.text + " FROM t"
					}
					got, meta, err := norm.Normalize(query, WithDBMS(dbms))
					if err != nil {
						failures = append(failures, fmt.Sprintf("err [dbms=%s cmt=%s left=%s] %q: %v", dbmsLabel(dbms), c.name, l.name, query, err))
						continue
					}
					if strings.Contains(got, secretComment) {
						failures = append(failures, fmt.Sprintf("comment leaked into normalized SQL [dbms=%s cmt=%s left=%s]: %q -> %q (comments=%v)",
							dbmsLabel(dbms), c.name, l.name, query, got, meta.Comments))
						continue
					}
					if len(meta.Comments) == 0 {
						failures = append(failures, fmt.Sprintf("comment not collected in metadata [dbms=%s cmt=%s left=%s]: %q -> %q",
							dbmsLabel(dbms), c.name, l.name, query, got))
					}
				}
			}
		}
		if len(failures) > 0 {
			t.Errorf("%d comment-boundary failures (showing up to 8):\n  %s",
				len(failures), strings.Join(failures[:min(8, len(failures))], "\n  "))
		}
	})

	t.Run("KeywordRecognitionAcrossBoundaries", func(t *testing.T) {
		kws := []struct {
			word     string
			wantType TokenType
		}{
			{"SELECT", COMMAND},
			{"FROM", KEYWORD},
			{"WHERE", KEYWORD},
			{"IS", KEYWORD},
			{"TRUE", BOOLEAN},
			{"FALSE", BOOLEAN},
			{"NULL", NULL},
		}
		boundaries := []struct {
			name     string
			suffix   string
			dialects []DBMSType
		}{
			{"eof", "", nil},
			{"space", " x", nil},
			{"lparen", "(x)", nil},
			{"rparen", ")", nil},
			{"comma", ",x", nil},
			{"semicolon", ";", nil},
			{"eq", "=1", nil},
			{"plus", "+1", nil},
			{"lt", "<1", nil},
			{"gt", ">1", nil},
			{"single_quote", "'a'", nil},
			{"double_quote", `"t"`, nil},
			{"backtick", "`t`", []DBMSType{DBMSMySQL}},
			{"multiline_comment", "/*c*/", nil},
			{"singleline_comment", "--c\n", nil},
		}
		var failures []string
		for _, dbms := range allDBMS {
			for _, kw := range kws {
				for _, b := range boundaries {
					if len(b.dialects) > 0 {
						ok := false
						for _, d := range b.dialects {
							if d == dbms {
								ok = true
							}
						}
						if !ok {
							continue
						}
					}
					input := kw.word + b.suffix
					tok := New(input, WithDBMS(dbms)).Scan()
					if tok.Type != kw.wantType || tok.Value != kw.word {
						failures = append(failures, fmt.Sprintf("dbms=%s input=%q: got {%v %q}, want {%v %q}",
							dbmsLabel(dbms), input, tok.Type, tok.Value, kw.wantType, kw.word))
					}
				}
			}
		}
		if len(failures) > 0 {
			t.Errorf("%d keyword-boundary failures (showing up to 10):\n  %s",
				len(failures), strings.Join(failures[:min(10, len(failures))], "\n  "))
		}
	})
}

func TestFormalVerifyLiteralNonLeakage(t *testing.T) {
	const strSecret = "SECRET99"
	const numSecret = "987654"

	type literalCase struct {
		name           string
		sql            string
		secret         string
		dialects       []DBMSType
		replaceBool    bool
		replaceNull    bool
		skipAfterSlash bool
	}

	literals := []literalCase{
		{name: "single_quoted", sql: `'SECRET99'`, secret: strSecret, skipAfterSlash: true},
		{name: "single_quoted_doubled", sql: `'a''SECRET99'`, secret: strSecret, skipAfterSlash: true},
		{name: "single_quoted_truncated", sql: `'SECRET99`, secret: strSecret, skipAfterSlash: true},
		{name: "single_quoted_trailing_backslash_then_secret", sql: `'\' AND b = 'SECRET99'`, secret: strSecret, dialects: []DBMSType{DBMSPostgres, DBMSSQLServer, DBMSOracle, DBMSDB2}, skipAfterSlash: true},
		{name: "mysql_double_quoted", sql: `"SECRET99"`, secret: strSecret, dialects: []DBMSType{DBMSMySQL}, skipAfterSlash: true},
		{name: "mysql_charset_introducer_double_quoted", sql: `_utf8"SECRET99"`, secret: strSecret, dialects: []DBMSType{DBMSMySQL}, skipAfterSlash: true},
		{name: "mysql_national_double_quoted", sql: `N"SECRET99"`, secret: strSecret, dialects: []DBMSType{DBMSMySQL}, skipAfterSlash: true},
		{name: "pg_escape_string", sql: `E'a\'SECRET99'`, secret: strSecret, dialects: []DBMSType{DBMSPostgres}, skipAfterSlash: true},
		{name: "pg_dollar_empty_tag", sql: `$$SECRET99$$`, secret: strSecret, dialects: []DBMSType{DBMSPostgres}, skipAfterSlash: true},
		{name: "pg_dollar_named_tag", sql: `$tag$SECRET99$tag$`, secret: strSecret, dialects: []DBMSType{DBMSPostgres}, skipAfterSlash: true},
		{name: "pg_dollar_unicode_tag", sql: `$é$SECRET99$é$`, secret: strSecret, dialects: []DBMSType{DBMSPostgres}, skipAfterSlash: true},
		{name: "pg_dollar_truncated", sql: `$tag$SECRET99`, secret: strSecret, dialects: []DBMSType{DBMSPostgres}, skipAfterSlash: true},
		{name: "oracle_alt_quote_bracket", sql: `q'[it's SECRET99]'`, secret: strSecret, dialects: []DBMSType{DBMSOracle}, skipAfterSlash: true},
		{name: "oracle_alt_quote_brace", sql: `nq'{a'b SECRET99}'`, secret: strSecret, dialects: []DBMSType{DBMSOracle}, skipAfterSlash: true},
		{name: "oracle_alt_quote_truncated", sql: `q'[it's SECRET99`, secret: strSecret, dialects: []DBMSType{DBMSOracle}, skipAfterSlash: true},
		{name: "decimal", sql: `987654`, secret: numSecret},
		{name: "negative_decimal", sql: `-987654`, secret: numSecret},
		{name: "leading_dot_decimal", sql: `.987654`, secret: numSecret},
		{name: "leading_zero_scientific", sql: `01e987654`, secret: numSecret},
		{name: "hex", sql: `0x987654`, secret: numSecret},
		{name: "signed_hex", sql: `-0x987654`, secret: numSecret},
		{name: "binary", sql: `0b10110101`, secret: "10110101"},
		{name: "octal", sql: `0o765432`, secret: "765432"},
		{name: "underscored_decimal", sql: `987_654`, secret: "654", dialects: []DBMSType{DBMSPostgres}},
		{name: "boolean_true", sql: `TRUE`, secret: "TRUE", replaceBool: true, skipAfterSlash: true},
		{name: "boolean_false", sql: `FALSE`, secret: "FALSE", replaceBool: true, skipAfterSlash: true},
		{name: "null_literal", sql: `NULL`, secret: "NULL", replaceNull: true, skipAfterSlash: true},
	}

	type leftCtx struct {
		name     string
		prefix   string
		isSlash  bool
		dialects []DBMSType
	}
	leftContexts := []leftCtx{
		{name: "after_space", prefix: "SELECT "},
		{name: "after_eq_nospace", prefix: "SELECT * FROM t WHERE col="},
		{name: "after_gt_nospace", prefix: "SELECT * FROM t WHERE col>"},
		{name: "after_div_nospace", prefix: "SELECT col/", isSlash: true},
		{name: "after_eq_multiline_comment", prefix: "SELECT * FROM t WHERE col=/*c*/"},
		{name: "after_eq_multiline_comment_apostrophe", prefix: "SELECT * FROM t WHERE col=/*don't*/"},
		{name: "after_eq_line_comment_apostrophe", prefix: "SELECT * FROM t WHERE col=--don't\n"},
		{name: "after_nested_multiline_comment", prefix: "SELECT /* outer /* inner */ ' */ ", dialects: []DBMSType{DBMSPostgres, DBMSSQLServer, DBMSDB2}},
		{name: "after_lparen", prefix: "SELECT ("},
	}

	type rightCtx struct {
		name   string
		suffix string
	}
	rightContexts := []rightCtx{
		{name: "eof", suffix: ""},
		{name: "space_from", suffix: " FROM t"},
		{name: "semicolon", suffix: ";"},
		{name: "eq_rhs", suffix: "=x"},
		{name: "line_comment", suffix: "--c\n"},
		{name: "multiline_comment", suffix: "/*c*/"},
	}

	dialectAllowed := func(list []DBMSType, d DBMSType) bool {
		if len(list) == 0 {
			return true
		}
		for _, x := range list {
			if x == d {
				return true
			}
		}
		return false
	}

	for _, lit := range literals {
		t.Run(lit.name, func(t *testing.T) {
			obf := NewObfuscator(
				WithReplaceBoolean(lit.replaceBool),
				WithReplaceNull(lit.replaceNull),
			)
			norm := NewNormalizer()
			var failures []string
			for _, dbms := range allDBMS {
				if !dialectAllowed(lit.dialects, dbms) {
					continue
				}
				for _, lc := range leftContexts {
					if !dialectAllowed(lc.dialects, dbms) {
						continue
					}
					if lc.isSlash && lit.skipAfterSlash {
						continue
					}
					for _, rc := range rightContexts {
						if strings.Contains(lit.name, "truncated") && rc.name != "eof" {
							continue
						}
						if lit.name == "single_quoted_trailing_backslash_then_secret" && rc.name != "eof" && rc.name != "semicolon" {
							continue
						}
						query := lc.prefix + lit.sql + rc.suffix

						gotObf := obf.Obfuscate(query, WithDBMS(dbms))
						if strings.Contains(gotObf, lit.secret) {
							failures = append(failures, fmt.Sprintf("Obfuscate leaked %q [dbms=%s left=%s right=%s]: input=%q -> got=%q",
								lit.secret, dbmsLabel(dbms), lc.name, rc.name, query, gotObf))
							break
						}
						gotNorm, _, err := ObfuscateAndNormalize(query, obf, norm, WithDBMS(dbms))
						if err != nil {
							failures = append(failures, fmt.Sprintf("ObfuscateAndNormalize error [dbms=%s left=%s right=%s]: input=%q -> err=%v",
								dbmsLabel(dbms), lc.name, rc.name, query, err))
							break
						}
						if strings.Contains(gotNorm, lit.secret) {
							failures = append(failures, fmt.Sprintf("ObfuscateAndNormalize leaked %q [dbms=%s left=%s right=%s]: input=%q -> got=%q",
								lit.secret, dbmsLabel(dbms), lc.name, rc.name, query, gotNorm))
							break
						}
					}
				}
			}
			if len(failures) > 0 {
				t.Errorf("%d context/dialect leaks found (showing up to 5):\n  %s",
					len(failures), strings.Join(failures[:min(5, len(failures))], "\n  "))
			}
		})
	}
}

func TestFormalVerifyWorkingSQLStructure(t *testing.T) {
	obf := NewObfuscator(
		WithReplaceBoolean(true),
		WithReplaceNull(true),
		WithReplacePositionalParameter(true),
		WithDollarQuotedFunc(true),
	)
	norm := NewNormalizer(
		WithCollectTables(true),
		WithCollectCommands(true),
		WithCollectComments(true),
		WithCollectProcedures(true),
		WithKeepSQLAlias(false),
	)

	selectExprs := []string{
		"*",
		"a, b AS alias_b",
		"CAST(x AS integer) AS c_int",
		"CAST(x AS TIMESTAMP WITH TIME ZONE)",
		"COALESCE(1, a, 2, 3)",
		"f(1, 2 + 3)",
		"(1 AS a, 2 AS b)",
		"CASE WHEN x = 1 THEN 'yes' ELSE 'no' END AS flag",
		"EXTRACT(epoch FROM created_at)",
	}
	whereClauses := []string{
		"",
		" WHERE id IN (1, 2, 3)",
		" WHERE id IN (1, a)",
		" WHERE a=-42 AND b!=1",
		" WHERE x = 'hello' AND y IS NOT NULL",
	}
	fromClauses := []string{
		" FROM t1",
		" FROM t1, t2",
		" FROM t1 AS a JOIN t2 AS b ON a.id = b.id",
	}

	var balanceFails, commaFails, castFails []string

	checkBalanced := func(sql string) error {
		pDepth, bDepth := 0, 0
		lexer := New(sql)
		for {
			tok := lexer.Scan()
			if tok.Type == EOF {
				break
			}
			if tok.Type == PUNCTUATION {
				switch tok.Value {
				case "(":
					pDepth++
				case ")":
					pDepth--
					if pDepth < 0 {
						return fmt.Errorf("negative ')' depth in %q", sql)
					}
				case "[":
					bDepth++
				case "]":
					bDepth--
					if bDepth < 0 {
						return fmt.Errorf("negative ']' depth in %q", sql)
					}
				}
			}
		}
		if pDepth != 0 || bDepth != 0 {
			return fmt.Errorf("unbalanced parens=%d brackets=%d in %q", pDepth, bDepth, sql)
		}
		return nil
	}

	for _, sel := range selectExprs {
		for _, frm := range fromClauses {
			for _, whr := range whereClauses {
				variants := []string{
					"SELECT " + sel + frm + whr,
					"(SELECT " + sel + frm + whr + ") UNION (SELECT 1)",
					"WITH c AS MATERIALIZED (SELECT " + sel + frm + whr + ") SELECT * FROM c",
				}
				for _, q := range variants {
					got, meta, err := ObfuscateAndNormalize(q, obf, norm)
					if err != nil {
						t.Fatalf("unexpected err on %q: %v", q, err)
					}
					if err := checkMetadataAccounting(meta); err != nil {
						t.Errorf("metadata accounting on %q: %v", q, err)
					}
					if err := checkBalanced(got); err != nil {
						balanceFails = append(balanceFails, fmt.Sprintf("in=%q -> %v", q, err))
					}
					if strings.HasPrefix(got, ",") || strings.Contains(got, ", )") || strings.Contains(got, ", ]") || strings.Contains(got, "( ,") {
						commaFails = append(commaFails, fmt.Sprintf("in=%q -> out=%q", q, got))
					}
					if strings.Contains(q, "CAST(x AS integer)") && !strings.Contains(got, "AS integer") {
						castFails = append(castFails, fmt.Sprintf("in=%q -> out=%q", q, got))
					}
					if strings.Contains(q, "AS MATERIALIZED") && !strings.Contains(got, "AS MATERIALIZED (") {
						castFails = append(castFails, fmt.Sprintf("in=%q -> out=%q", q, got))
					}
				}
			}
		}
	}

	if len(balanceFails) > 0 {
		t.Errorf("Working-SQL bracket/paren balance failed on %d queries (showing up to 5):\n  %s",
			len(balanceFails), strings.Join(balanceFails[:min(5, len(balanceFails))], "\n  "))
	}
	if len(commaFails) > 0 {
		t.Errorf("Working-SQL comma syntax corrupted on %d queries (showing up to 5):\n  %s",
			len(commaFails), strings.Join(commaFails[:min(5, len(commaFails))], "\n  "))
	}
	if len(castFails) > 0 {
		t.Errorf("Working-SQL CAST/MATERIALIZED preservation failed on %d queries (showing up to 5):\n  %s",
			len(castFails), strings.Join(castFails[:min(5, len(castFails))], "\n  "))
	}

	t.Run("MultiCTEExcludedFromTables", func(t *testing.T) {
		q := "WITH cte_one AS (SELECT * FROM real_t1), cte_two AS (SELECT * FROM cte_one) SELECT * FROM cte_two JOIN real_t2 ON cte_two.id = real_t2.id"
		_, meta, err := ObfuscateAndNormalize(q, obf, norm, WithDBMS(DBMSPostgres))
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		for _, tbl := range meta.Tables {
			if tbl == "cte_one" || tbl == "cte_two" {
				t.Errorf("CTE name %q leaked into StatementMetadata.Tables=%v for query %q", tbl, meta.Tables, q)
			}
		}
	})
}
