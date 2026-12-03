# Conjecture 199 for connectivity three

> David Torcivia, *Graffiti Conjecture 199 for connectivity three: a proof without computer search* (December 2026)

**Theorem.** Every connected graph `G` with vertex connectivity `kappa(G) = 3` and no induced tree on six vertices has a Hamiltonian path.

This is the case `kappa = 3` of Conjecture 199 (if `tree(G) <= kappa(G) + 2` then `G` has a Hamiltonian path). The main paper in this repository reduces that case to a finite check; this paper proves it outright. The conjecture remains open for `kappa >= 4`.

- `paper/` — LaTeX sources and `kappa3.pdf`. Build with [tectonic](https://tectonic-typesetting.github.io/): `tectonic main.tex`. The paper cites the main paper (`../paper/`) for the cases `kappa <= 2`, the path-and-cycles cover theorem and one lemma on induced trees; everything else is proved in full.
- `lean/` — a Lean 4 formalisation of the theorem, including the cover theorem it cites; see `lean/README.md`.
- `verification/` — programs and logs of an independent, computer-assisted check of the same statement. See `verification/README.md` for what it does and does not establish.

## Status

This is a preprint and has not been peer reviewed, and no human expert has checked the proof. The theorem has been formally verified in Lean 4 (see `lean/`): the statement is the formal-conjectures statement of Conjecture 199 with the extra hypothesis that the vertex connectivity equals 3.

The proof was developed with large language models under the author's direction. The mathematical argument was found for the most part by Gemini 4 Neon; Claude (Anthropic) coordinated the work, refereed it and edited the text; the consolidated paper was written out and refereed with Astra 6.2. The text was checked in several rounds by separate model sessions, including sessions that saw only the paper; each round found local slips, which were corrected, and none found a flaw in the argument. A careful reader should expect that some slips remain. Statements about arbitrary graphs were tested by exhaustive computation on small graphs where that was possible; the main argument cannot be tested this way, because no small graph resembles a counterexample.

Corrections and comments are welcome.
