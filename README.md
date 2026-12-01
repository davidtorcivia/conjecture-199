# Induced trees, connectivity and Hamiltonian paths: progress on Graffiti Conjecture 199

This repository contains the paper

> David Torcivia, *Induced trees, connectivity and Hamiltonian paths: progress on Graffiti Conjecture 199* (2026)

together with the programs, logs and exact certificates behind its computer-assisted statements.

**Conjecture 199** (Graffiti.pc; *Written on the Wall II*): if `G` is a connected graph with `tree(G) <= kappa(G) + 2`, then `G` has a Hamiltonian path. Here `tree(G)` is the largest order of an induced subgraph that is a tree and `kappa(G)` is the vertex connectivity. The conjecture is open; this paper does not settle it.

## What the paper proves

Under the hypothesis `tree(G) <= kappa(G) + 2`:

- `c(G - A) <= |A| + 1` for every vertex set `A`;
- if `G` is not 1-tough then `G` has a Hamiltonian path (so the conjecture is reduced to 1-tough graphs); the proof uses two finite computer checks;
- `G` has a spanning subgraph consisting of one path and cycles; for `kappa >= 3` every Tutte-type counting obstruction to a Hamiltonian path is absent; 1-tough graphs with odd `kappa` have a 2-factor;
- the conjecture holds for `kappa <= 2`, bipartite graphs, claw-free graphs and interval graphs, and (computer-assisted, with exact rational certificates) for split graphs with `kappa <= 11`;
- for `kappa = 3` the conjecture follows from the Hamiltonicity of 3-connected 1-tough graphs with `tree <= 5`;
- examples showing which natural routes fail, including triangle-free graphs satisfying the hypothesis whose independence number exceeds `kappa + 1`.

Several of the smaller results were obtained independently, and formally verified in Lean, by contributors to the [Left to Solve](https://github.com/lefttosolve2/open-math-agents) project; the paper's "Related work" section lists the overlaps.

## Status and verification

**No part of the paper has been formally verified, and no human has checked the proofs line by line.** The mathematical arguments were developed with large language models (Anthropic's Claude models), which proposed, wrote and cross-checked the proofs and wrote the programs; the author directed the work. Each section was re-derived by a separate model session that was given only the text and asked to find errors, and, where feasible, statements were tested by exhaustive computation on small graphs with independently written programs. Statements that depend on a computation are marked *computer-assisted* in the paper, which says in each case what was computed. Some statements are explicitly conditional or marked unverified (in particular the size bounds in the section on `kappa = 3`). Treat the paper as an unrefereed preprint.

## Contents

- `paper/` — LaTeX sources and `main.pdf`. Build with [tectonic](https://tectonic-typesetting.github.io/): `tectonic main.tex`.
- `programs/` — the full working set of programs written during the project (Python 3 and C), not only those cited: the paper names the ones it relies on. `programs/trianglefree/` holds the programs for the section on triangle-free graphs (two independently written sets). Python dependencies are in `programs/requirements.txt`; graph enumeration uses `geng`/`genbg` from [nauty](https://pallini.di.uniroma1.it/). Many programs are exploratory and undocumented.
- `logs/` — logs of the runs cited in the paper, including the certified runs for split graphs (`exactcert*.log`) and the finite checks for the theorem on graphs that are not 1-tough (`nt_*_run*.log`), plus other logs kept for the record. Logs of runs that were still in progress at the time of release are not included.

Local file paths in programs and logs have been replaced by placeholders, so some programs need their paths adjusted before they run.

## Licence

The paper (`paper/`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The programs (`programs/`) are licensed under the MIT licence (see `LICENSE`).
