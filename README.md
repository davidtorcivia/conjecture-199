# Induced trees, connectivity and Hamiltonian paths: progress on Graffiti Conjecture 199

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24703991.svg)](https://doi.org/10.5281/zenodo.24703991)

This repository contains the paper

> David Torcivia, *Induced trees, connectivity and Hamiltonian paths: progress on Graffiti Conjecture 199* (2026)

together with the programs, logs and exact certificates behind its computer-assisted statements. Archived on Zenodo: [doi:10.5281/zenodo.24703991](https://doi.org/10.5281/zenodo.24703991) (all versions; version 1.0 is doi:10.5281/zenodo.24703992).

**Conjecture 199** (Graffiti.pc; *Written on the Wall II*): if `G` is a connected graph with `tree(G) <= kappa(G) + 2`, then `G` has a Hamiltonian path. Here `tree(G)` is the largest order of an induced subgraph that is a tree and `kappa(G)` is the vertex connectivity. The conjecture is open; this paper does not settle it.

## What the paper proves

Under the hypothesis `tree(G) <= kappa(G) + 2`:

- `c(G - A) <= |A| + 1` for every vertex set `A`;
- if `G` is not 1-tough then `G` has a Hamiltonian path (so the conjecture is reduced to 1-tough graphs); the proof uses two finite computer checks;
- `G` has a spanning subgraph consisting of one path and cycles; for `kappa >= 3` every Tutte-type counting obstruction to a Hamiltonian path is absent; 1-tough graphs with odd `kappa` have a 2-factor;
- the conjecture holds for `kappa <= 2`, bipartite graphs, claw-free graphs and interval graphs, and (computer-assisted, with exact rational certificates) for split graphs with `kappa <= 11`;
- for `kappa = 3` the conjecture follows from the Hamiltonicity of 3-connected 1-tough graphs with `tree <= 5`; **this case is now proved in a separate paper, see [`kappa3/`](kappa3/)**;
- examples showing which natural routes fail, including triangle-free graphs satisfying the hypothesis whose independence number exceeds `kappa + 1`.

Several of the smaller results were obtained independently, and formally verified in Lean, by contributors to the [Left to Solve](https://github.com/lefttosolve2/open-math-agents) project; the paper's "Related work" section lists the overlaps.

## Connectivity three (added December 2026, version 1.1)

The directory [`kappa3/`](kappa3/) contains a second paper,

> David Torcivia, *Graffiti Conjecture 199 for connectivity three: a proof without computer search* (2026)

which proves the conjecture for `kappa(G) = 3`: every connected graph with vertex connectivity 3 and no induced tree on six vertices has a Hamiltonian path. It also contains the programs and logs of an independent computer-assisted check of the same statement. That theorem has been formally verified in Lean 4: see [`kappa3/lean/`](kappa3/lean/). See [`kappa3/README.md`](kappa3/README.md) for the status of that proof. The main paper in `paper/` is unchanged from version 1.0.

## Status

This is a preprint and has not been peer reviewed. The arguments were developed with the help of large language models (Anthropic's Claude models) under the author's direction, and the proofs in the main paper have not been formally verified (the `kappa = 3` theorem of the second paper has been: see `kappa3/lean/`). Each section was cross-checked by a separate model session working only from the text, and, where feasible, statements were tested by exhaustive computation on small graphs with independently written programs.

In the paper, statements that rely on a computation are marked *computer-assisted*, with a description of what was computed, and a few statements are given as conditional (notably the size bounds in the section on `kappa = 3`). Corrections and comments are welcome.

## Contents

- `paper/` — LaTeX sources and `main.pdf`. Build with [tectonic](https://tectonic-typesetting.github.io/): `tectonic main.tex`.
- `programs/` — the full working set of programs written during the project (Python 3 and C), not only those cited: the paper names the ones it relies on. `programs/trianglefree/` holds the programs for the section on triangle-free graphs (two independently written sets). Python dependencies are in `programs/requirements.txt`; graph enumeration uses `geng`/`genbg` from [nauty](https://pallini.di.uniroma1.it/). Some of them are exploratory.
- `logs/` — logs of the runs cited in the paper, including the certified runs for split graphs (`exactcert*.log`) and the finite checks for the theorem on graphs that are not 1-tough (`nt_*_run*.log`), plus other logs kept for the record. Logs of runs that were still in progress at the time of release are not included.

Local file paths in programs and logs have been replaced by placeholders, so a few programs need their paths adjusted before they run.

## Licence

The paper (`paper/`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The programs (`programs/`) are licensed under the MIT licence (see `LICENSE`).
