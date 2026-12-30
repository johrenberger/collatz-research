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
