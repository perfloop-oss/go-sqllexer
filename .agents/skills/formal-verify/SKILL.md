---
name: formal-verify
description: >-
  Run bounded exhaustive formal verification against go-sqllexer's lexer,
  obfuscator, normalizer, and ObfuscateAndNormalize pipeline. Use when editing
  sqllexer.go, sqllexer_utils.go, obfuscator.go, normalizer.go,
  obfuscate_and_normalize.go, or is_predicate.go.
---

# Formal verify `go-sqllexer`

This skill runs the bounded exhaustive verification tests in `formal_verify_test.go` (build tag `formalverify`) directly against the Go package.

`go-sqllexer` is a single-threaded string and token transformer with byte-level UTF-8 rules. Go has no production code-level verifier for Go 1.25 standard library packages. Running exhaustive byte sweeps, automatic byte equivalence-class discovery, and an explicit-state BFS explorer directly on the compiled Go code avoids model drift and runs in under one second with only `go >= 1.25`.

## Coverage record

- Sync commit: `2677103dd0cabdc3b62bbaf2464a460bd6218126` (v0.2.7)
- Covered files:
  - `sqllexer.go`: `Lexer.Scan`, `lookAhead`, `peek`, `nextBy`, `next`, `matchAt`, `scanNumberWithLeadingSign`, `scanNumber`, `scanNumberic`, `scanDecimalNumber`, `scanHexNumber`, `scanBinaryNumber`, `scanPrefixedOctalNumber`, `scanOctalNumber`, `scanStringWithDelimiter`, `stringBackslashEscapes`, `hasPostgresEscapeStringPrefix`, `isOracleQuotedStringStart`, `scanOracleQuotedString`, `scanIdentifier`, `scanIdentifierRest`, `skipQuotedIdentifierPart`, `scanDoubleQuotedIdentifier`, `scanDoubleQuotedIdentifierComponent`, `scanMySQLQualifiedIdentifierComponent`, `checkForSpacesInIdentifier`, `compactMySQLQualifiedIdentifier`, `scanOperator`, `scanSingleLineComment`, `scanMultiLineComment`, `scanDollarQuotedString`, `scanPositionalParameter`, `scanBindParameter`, `scanSystemVariable`, `scanUnknown`, `emit`
  - `sqllexer_utils.go`: `getDBMSFromAlias`, `buildCombinedTrie`, `extractContext`, `replaceDigits`, `trimQuotes`, `isEOF`, `isIdentifier`, `isUnquotedIdentifier`, `isOperator`, `isPunctuation`, `isValueToken`
  - `obfuscator.go`: `Obfuscator.Obfuscate`, `Obfuscator.ObfuscateTokenValue`
  - `normalizer.go`: `Normalizer.Normalize`, `normalize`, `normalizeToken`, `collectMetadata`, `normalizeSQL`, `headState`, `trackCastParens`, `isObfuscatedValueGroupable`, `shouldStripIdentifierQuotes`, `appendSpace`, `metadataSet.addMetadata`
  - `obfuscate_and_normalize.go`: `ObfuscateAndNormalize`
  - `is_predicate.go`: `isPredicateContext.keep`, `isPredicateContext.advance`, `canonicalizeISLiteral`

### Check whether a change touches verified code

Run this command:

```sh
	git diff --name-only 2677103dd0cabdc3b62bbaf2464a460bd6218126 -- \
		sqllexer.go sqllexer_utils.go obfuscator.go normalizer.go \
		obfuscate_and_normalize.go is_predicate.go
```

If git prints any of those files, run the verification commands below.

## Run the checks

Run the full formal verification suite:

```sh
	go test -tags=formalverify -v -run '^TestFormalVerify' .
```

Run the concurrent race check:

```sh
	go test -race -tags=formalverify -v -run '^TestFormalVerifyConcurrencyAndConsumerContracts$/^ConcurrentSharedObfuscatorAndNormalizer$' .
```

Run a single check:

```sh
	go test -tags=formalverify -v -run '^TestFormalVerifyExhaustiveBytesAndUnicode$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyLexerSoundness$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyNormalizerBFSModelCheck$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyEveryOffsetTruncation$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyIdempotenceAndEquivalence$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyOperatorBoundaries$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyBackingArrayNonPinning$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyConcurrencyAndConsumerContracts$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyISPredicate$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyRealSQLCorpus$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyCommentAndKeywordBoundaries$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyLiteralNonLeakage$' .
	go test -tags=formalverify -v -run '^TestFormalVerifyWorkingSQLStructure$' .
```

Normal `go test ./...` does not compile `formal_verify_test.go`.

## Properties and bounds

1. `TestFormalVerifyExhaustiveBytesAndUnicode` checks that all 256 single bytes (including NUL `0x00`), all 65,536 2-byte pairs across 7 DBMS modes (458,752 runs), all length-3 strings over 23 auto-discovered byte equivalence classes (85,169 runs), 24 Unicode categories across 9 SQL contexts, and 12 malformed UTF-8 inputs terminate, partition bytes without loss, and never split valid UTF-8 runes.
2. `TestFormalVerifyLexerSoundness` checks lossless byte partitioning on all length 1 to 4 strings over 15 core delimiter symbols across 7 DBMS modes (354,375 runs), all length 1 to 3 strings over 20 symbols including NUL (58,940 runs), Oracle invalid UTF-8 delimiters, Unicode function classification, and `hasQuotes` reset hygiene.
3. `TestFormalVerifyNormalizerBFSModelCheck` explores all reachable `Normalizer` control states (up to depth 10) for metadata-collection purity, `StatementMetadata.Size` accounting, `headState` buffer routing, placeholder grouping invariants, `castParens` nesting across depths 61 to 70, and `$func$` DBMS option propagation.
4. `TestFormalVerifyEveryOffsetTruncation` slices 19 multi-dialect queries at every byte offset and checks termination, byte partitioning, metadata accounting, and non-leakage of any 4-byte or longer secret prefix.
5. `TestFormalVerifyIdempotenceAndEquivalence` checks `f(f(q)) == f(q)` and single-pass `ObfuscateAndNormalize(q)` equals two-pass `Normalize(Obfuscate(q))` across 16 queries, 7 DBMS modes, and 7 option combinations (784 combinations).
6. `TestFormalVerifyOperatorBoundaries` checks that removing whitespace between 9 binary operators and `@p1`, `:p1` (Oracle), `$1`, `?`, or `-42` produces the same normalized SQL and bind-parameter replacement as the spaced form across all 7 DBMS modes.
7. `TestFormalVerifyBackingArrayNonPinning` checks that outputs and metadata slices do not share memory with 64KB-padded inputs across 10 token classes, 7 DBMS modes, and all 3 APIs (210 runs).
8. `TestFormalVerifyConcurrencyAndConsumerContracts` runs 8 goroutines against shared `Obfuscator` and `Normalizer` instances under `-race`, checks OpenTelemetry `redactionprocessor` to Datadog Agent DBM composition, checks Datadog eBPF USM `Size > 0` implies non-empty `Tables`, and checks PostgreSQL `pg_stat_activity` vs `pg_stat_statements` convergence.
9. `TestFormalVerifyISPredicate` verifies all 37,448 1-to-5-token PostgreSQL sequences against an independent oracle and checks that non-PostgreSQL dialects ignore `WithKeepISPredicate(true)`.
10. `TestFormalVerifyRealSQLCorpus` runs 7 invariants across all 373 `testdata/` queries (`LexerSoundness`, `ObfuscateIdempotence`, `MetadataCollectionPurity`, `MetadataAccounting`, `WorkingSQLSyntax`, `BackingArrayNonPinning`, and `TruncationSafety`).
11. `TestFormalVerifyCommentAndKeywordBoundaries` checks that comments adjacent to any token are stripped and collected, and that keywords before operators, quotes, comments, punctuation, spaces, or EOF keep their keyword token type.
12. `TestFormalVerifyLiteralNonLeakage` checks 27 literal classes (including MySQL charset introducers and leading-zero scientific notation) across 7 DBMS modes, 9 left contexts (including unspaced division `col/<number>`, operators before comments with apostrophes, and nested comments), and 6 right contexts so no secret payload survives obfuscation.
13. `TestFormalVerifyWorkingSQLStructure` checks 405 CFG-generated SQL statements for balanced parentheses and brackets, valid comma syntax, preservation of `CAST ... AS type` and `AS MATERIALIZED`, and exclusion of multi-CTE names from `StatementMetadata.Tables`.

## Triage failures

1. Replay the minimal counterexample directly against the Go API.
2. Classify each real violation into one of three tiers. Never weaken a property to silence a failure.
   - Tier 1 (Real SQL bug). Fails on `testdata/` or lifts from a minimal token sequence to valid SQL that a database executes.
   - Tier 2 (Defensive robustness bug). Panics, stalls, drops bytes, leaks memory, or over-advances on raw, malformed, or truncated input.
   - Tier 3 (Internal invariant smell). Real internal state divergence on non-SQL input that does not lift to valid SQL today.
3. Update `formal_verify_test.go` only when a promise changed on purpose and is backed by commit history, doc comments, changelog notes, and unit tests.
4. Move the sync commit forward only after reviewing every diff to covered files and confirming the suite passes. When commits land without rechecking, run `/maintain-formal-verification` (`.agents/skills/maintain-formal-verification/SKILL.md`).

## What is not covered

- Unbounded proofs for arbitrary input sizes. Go has no deductive verifier for Go 1.25 standard library code.
- Full SQL parser AST equivalence. `go-sqllexer` is a streaming lexer that handles truncated queries parsers reject and uses 1-token table indicators.
- Downstream wrapper code in `datadog-agent/pkg/obfuscate` or `opentelemetry-collector-contrib`. Circular Go module dependencies prevent importing those packages here.
