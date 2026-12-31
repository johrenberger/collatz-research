# Local research search pilot (#167)

This prototype indexes tracked Lean source and three explicitly allowlisted research
documents from a Git commit into a local SQLite FTS5 file. It is navigation, not a
proof or an authoritative Lean parser. No embeddings, Mathlib, GitHub content, or
external services are included in this initial slice.

```sh
python3 scripts/research_search.py build /absolute/path/outside/checkout/index.sqlite --ref HEAD
python3 scripts/research_search.py query /absolute/path/outside/checkout/index.sqlite 'ResidualDescent' --ref HEAD
```

The build resolves the source to a full commit SHA and reads tracked Git blobs;
uncommitted changes are not indexed. It refuses to overwrite an existing index or
put the index inside this checkout. The query compares the recorded SHA to the
specified ref and returns a stale flag; check it before relying on any result.
It returns at most five results with paths, line ranges, module, and a manifest
tier when matched. The `manifest_approved_axioms` field is an approved-axiom list,
**not** a claim of the actual transitive axiom dependencies. Unmatched entries are
`unclassified`, not axiom-free. Git references should be locally trusted; avoid
indexing material that the owner does not authorize for local storage.

Lean declarations are found with a simple line regex, not Lean's parser: nested
namespaces, comments, modifiers, multiline declarations, generated declarations,
and declaration boundaries can be misidentified or missed. Markdown is split by
headings. Result ranges are navigation aids, not proof boundaries. FTS tokenizes
symbols and joins query words with OR; it may return unrelated results and cannot
reliably interpret natural-language questions. Check the source at the recorded
revision and the actual Lean types, hypotheses and axiom audit.

## Remaining evaluation

Prepare manually judged, held-out benchmark questions and compare git grep and
FTS on top-five relevance, citation accuracy, latency and index/build size. Measure
before claiming improvement. Consider pinned Mathlib and local embeddings only
after the baseline evaluation, and do not send corpus data to an external provider
without explicit authorization. This pilot does not modify the proof workflow.

## Initial baseline (2026-12-30)

Dataset: `benchmarks/research-search.json`; source commit
`26188be2b0cf37bf4572b2afd7871a0a7abaac73`. The implementer selected both
questions and one known-relevant source path per answerable case; relevance
judgments are not independently reviewed or exhaustive. The ten held-out cases
were declared separately from the ten tuning cases, but were authored together,
so treat this as an exploratory split, not an independent generalization test.
Each half contains five exact symbol queries, four natural-language queries, and
one synthetic no-match query.

Reproduce using a fresh index path outside the checkout:

```sh
python3 scripts/research_search.py build /absolute/path/index.sqlite --ref 26188be2b0cf37bf4572b2afd7871a0a7abaac73
python3 scripts/benchmark_research_search.py /absolute/path/index.sqlite > /absolute/path/results.json
```

On one local run, the index was 1,134,592 bytes and built in 0.298 seconds.
For each half, the designated source path was in the top five for 8/9 answerable
FTS queries and 5/9 raw `git grep` queries. Each method returned no result for
both synthetic no-match cases. Median subprocess wall times, including startup,
were 57.83 ms FTS versus 7.89 ms grep on tuning; held-out medians were 58.16 ms
versus 7.32 ms. Results depend on machine and cache state. The benchmark sends
the entire natural-language query verbatim to case-insensitive fixed-string grep;
that is a deliberately simple raw-query baseline, not a capable human searcher
choosing keywords. FTS ranks chunks while grep returns matching lines, so top-five units differ;
multiple lines or chunks from one file can reduce path diversity.

All 89 returned FTS ranges were within their source files. For the 66 named
results, the indicated start line contained the extracted name; 23 unnamed
preambles were not subject to that name check. These checks do **not** establish
semantic relevance, correct Lean declaration boundaries, complete hypotheses,
or valid proof/axiom claims. The excluded approved-axiom manifest is used for
metadata only, not text search. The benchmark did not evaluate retrieval of the
actual axiom dependency set, Mathlib, embeddings, or stale external documents.
The two named misses in this run were questions about the theorem-status ledger.
No embedding model has been evaluated, and this result does not establish a vector
search benefit. A broader, independently judged benchmark and alternative keyword
baselines are needed before choosing production architecture.

### Judged citation ranges

For the nine answerable held-out queries, the dataset now records one manually
selected target declaration or section range per query at the pinned revision.
The benchmark captures `git grep -n -z` file and line numbers. A citation hit
requires a result's path and its *start line* (for FTS, the chunk anchor; for
grep, the matched line) to fall within a judged range. Both methods are scored
against the same ranges and limited to five results. On the local run, grep
scored 5/9 and FTS 6/9 citation hits. These are top-five hit rates on a small,
non-exhaustive, self-judged set, not precision, independent validation, or proof
of semantic accuracy. A broad section, especially the theorem ledger, can make
the anchor test permissive; the cited source still needs human inspection.
The synthetic no-answer case has no judged range and is reported separately.
