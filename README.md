# The welfare cost of fair division under bounded dispersion

The [paper](main.pdf) presents the proofs and [assumption ledger](assumptions.tsv).
All final allocations are complete. The model permits arbitrary positive
additive values without equalizing agents' total values. The foundational
theorems also cover nonnegative values.

## What the prices mean

The ordinary price uses the **largest** welfare within the required
outcomes. The strong price uses the smallest. Ratios exclude zero optima.
Write R for the largest ratio between two agents' values for the same good.

| Criterion | With cap R | Without cap |
| --- | --- | --- |
| Best EF1 | nR/(R+n-1) | n |
| Best EFX on the covered domain | nR/(R+n-1) | n |
| Best MNW for n at least 2 | R | unbounded |
| Strong EF1, EFX or MNW for n at least 2 | R | unbounded |

Every one-agent price is one. The covered EFX domain includes all two-agent
profiles, all markets with at most n+1 goods and all profiles with a
partition satisfying EFX for every assignment of bundles to agents. It
includes proportional rows. A general complete EFX theorem beyond this
union is unresolved here. Strong prices compare existing outcomes.
The uncapped EF1 constant was already known. The paper develops a
dispersion refinement and a matching contrast with Nash selection.
The literature discussion makes no claim of exhaustive priority review.

MNW first maximizes the number of positive utilities and then their
product. This convention matters when there are fewer goods than agents.
EFX tests positively valued deletions. EFX0 tests every deletion.

## Reproduce

Use Linux, Lean 4.33.1, the pinned Mathlib revision in the Lake manifest,
Python 3.14.8, Tectonic 0.17.0 with its cached TeX bundle, Poppler
utilities and GNU coreutils. Run the following from this directory.

```sh
./build.sh
sha256sum --check SHA256SUMS.txt
```

The script reuses the existing Lake package symlink. A fresh directory
can set PACKAGES_DIR to a prepared Lake packages directory. If the
adjacent cache is present it is selected automatically. Without a cache
the script asks Lake to fetch the pinned dependencies. Populate the TeX
cache once with `tectonic main.tex` if necessary. The release build uses
cached resources and deterministic mode. Matching compiler, TeX bundle,
fonts and Python version are recommended for byte-identical reproduction.
Only the working directory's own build products need regeneration.
Preserve shared dependencies and avoid cleaning a linked package tree.

Run `./replay.sh` after the build for two isolated source-only replays.
The script compares each generated file with the release byte for byte.

For a manual replay, copy the sources to an empty directory, omit the
four generated outputs and Audit.lean, and invoke build.sh with
PACKAGES_DIR set to the original prepared cache. Compare the two
SHA256SUMS.txt files with cmp. The manifest omits itself and .lake/.
Audit.lean is generated from all named theorem declarations. The audit
fails on a missing response, unrecognized declaration, forbidden proof
construct or dependency outside the standard three.

## Proof map

| Source | Main content |
| --- | --- |
| [Core](Fair/Core.lean) | Ownership, envy tests and proportionality |
| [Draft](Fair/Draft.lean) | Legal pick traces and cyclic welfare certificate |
| [Cycles](Fair/Cycles.lean) | Source gifts, improving permutations and finite traces |
| [Nash](Fair/Nash.lean) | Support, dominance, two-agent transfers and MNW |
| [Binary](Fair/Binary.lean) | Approval tests, optimum and strict separations |
| [Frontier](Fair/Frontier.lean) | Column inequalities, common partitions and size bounds |
| [Sharp](Fair/Sharp.lean) | Flat and asymmetric lower-bound families |
| [Two](Fair/Two.lean) | Least discrepancy cut and choice |
| [Extra](Fair/Extra.lean) | Final two picks by the last agent |
| [Prices](Fair/Prices.lean) | Necessary and sufficient threshold inequalities |

The Lean namespace is FD. The aggregate module is Fair.lean. The audit
covers 71 named theorems. The existence arguments certify finite legal
traces with classical choices. Executable versions of the draft and
envy-cycle algorithm are in [verify.py](verify.py). The [test report](verification.txt)
distinguishes exhaustive grids from additional instance families described
in Section 10. All comparisons use integers or fractions.
