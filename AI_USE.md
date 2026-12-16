# Use of AI systems

Generative AI was used substantially. The research direction, the question "what happens with three or
more polygons?", and the decision to pursue it came from the human author, Damjan Žakelj. Roles:

- **Astra (OpenAI GPT model), three separate windows** — two with earlier context, one fresh with no
  context — independently found the counterexample to the weighted bound (16 + 5√5 > 27) and proved the
  Euclidean bound and the reversibility theorem, by two different routes for the key Euclidean lemma.
  One window also produced an exact rational certificate that the weighted bound holds for all triples
  with 4 ≤ n_j ≤ 9, and a partial classification of triples up to 30.
- **Claude (Anthropic)** — wrote the problem prompts (prove-or-disprove style), preregistrations and the
  blind review prompt; checked every numerical claim with independent code; reviewed the proof line by
  line; read back the Lean statements before proofs existed; rebuilt the Lean proof independently from a
  fresh Lean/Mathlib installation; wrote this English write-up.
- **OpenAI coding agent (Codex / Astra windows)** — wrote the Lean 4 statements (committed first, with
  `sorry`) and then the Lean 4 proofs against those unchanged statements, plus the negative control.
- **Blind reviewers** — Neon and Grok, each in a fresh window that saw only the problem text and the
  proposed proof, judged the proof correct and complete (Neon with its own derivations and numerical
  checks; Grok mostly by restating the steps).
- **Literature search** — performed by a model with web access (see `RELATED_WORK.md` for scope).

Each step was preregistered: criteria and statements were committed before the step ran and were not
changed after results. The Lean statements' text and definitions are identical (SHA-256 checked) to the
version frozen before proving.
