# Reviewing the formal proof

## 1. Compare the definitions first

Read [Conjecture 4.2 on page 16](https://arxiv.org/pdf/2612.15972v1#page=16) alongside [Colours.lean](KimPark42/Colours.lean) and [KimPark42.lean](KimPark42.lean). A proof checker establishes a proposition about the definitions it receives. The most valuable human check is that these definitions say exactly what the paper intends.

* `Raw.node` assigns each of the $`m`$ colours a finite family of children. Multiple children may have the same colour. Each child is itself a finite rooted tree. These temporary indices allow explicit bijections.
* `Raw.Local` first quantifies one permutation of all $`m`$ colours at the current parent. For each colour it then requires a bijection between the corresponding sets of children. Recursive calls have their own colour permutation. Thus neither a single permutation shared across the whole tree nor an independent permutation for every edge is imposed.
* `Tree` is the quotient by this equivalence. `Raw.size` includes the root. `RawForest.Local` requires a bijection of components matching locally equivalent trees. `ForestClass` is the corresponding quotient. The size of a forest is the sum of the component sizes.
* `Tree.cutRoot` and `ForestClass.decompose` are equivalences. In the first, unused colours become empty groups. In the second, components are a multiset of tree classes. Both retain multiplicities.
* The public counts are `Nat.card (Tree.Sized m n)` and `Nat.card (ForestClass.Sized m n)`. Since `Nat.card` would be zero on an infinite type, inspect `Count.correct`, `Count.treeFinite` and `Count.forestFinite`. They establish finiteness on the required domains.

The final theorem has just the colour parameter and its lower bound. In namespace `KimPark` its type is

```lean
theorem conjecture42 (m : ℕ) (hm : 3 ≤ m) :
    (∀ n : ℕ, 1 ≤ n → t m n < 3 * f m (n-1)) ∧
    (∀ n : ℕ, 12 ≤ n → 2 * f m (n-1) < t m n)
```

The internal degree $`k`$ is $`n-1`$. In particular the first lower comparison is at $`k=11`$, and the first analytic comparison is at $`n=1025`$. The second theorem `sharpThreshold` uses addition to express the deficit of five, avoiding truncated subtraction in the natural numbers.

## 2. Follow the mathematical dependencies

Names in this table omit the common namespace `KimPark`.

| Proof step | Where to inspect |
| --- | --- |
| Marked multiset recurrence and its use for the quotients | [Bag.recurrence](KimPark42/Bags.lean), [Count.correct and Count.valid](KimPark42.lean) |
| Monotonicity in both the number of colours and group size | [Rec.comparison](KimPark42/Recurrence.lean) |
| Finite tests imply the recurrence through degree 1023 | [Fast.checked and Fast.separated](KimPark42/PackedProof.lean), [Rows](KimPark42/Rows.lean), [Rec.finiteRange](KimPark42/FullRange.lean) |
| Tail control from earlier upper bounds and the exact rational box | [Growth](KimPark42/Growth.lean), [Tail](KimPark42/Tail.lean), [Rational](KimPark42/Rational.lean), [Table.certify](KimPark42/Certify.lean) |
| Cycle polynomials and derivative identities | [Cycle](KimPark42/Cycle.lean), [Seed](KimPark42/Seed.lean), [Jet](KimPark42/Jet.lean) |
| Uniform estimates and construction of the real critical point | [Limits](KimPark42/Limits.lean), [Sensitivity](KimPark42/Sensitivity.lean), [Taylor](KimPark42/Taylor.lean), [Bend](KimPark42/Bend.lean) |
| Local implicit functions, root bounds and global uniqueness | [Kernel.propagate](KimPark42/Propagation.lean), [Near.interior and Root.jump](KimPark42/RootEstimates.lean), [Critical.pickUnique](KimPark42/Radial.lean) |
| Continuity on the closed rectangle and holomorphy inside | [Critical.continuousBranch, diffBranch and cutEst](KimPark42/Selection.lean) |
| Integral sign and recovery of the coefficient | [Rect.deformation](KimPark42/Contour.lean), [Rect.extract](KimPark42/Extract.lean), [Rect.coefficient](KimPark42/Shore.lean), [Family.large](KimPark42/Transfer.lean) |
| Coefficient identity, induction, and removal of auxiliary hypotheses | [Certified.transfer](KimPark42/Germs.lean), [Rec.allDegrees](KimPark42/Certify.lean), [conjecture42](KimPark42.lean) |

A few points warrant particular care.

1. The symbol 0 for the cap in the comparison table means unrestricted. The actual count in the theorem always has $`m\ge3`$. The finite comparison for $`m\ge8`$ takes the larger numerator and smaller denominator for each inequality separately.
2. [Verify](KimPark42/Verify.lean) and [Producer](KimPark42/Producer.lean) supply witnesses. Incorrect witness entries must still pass the proved tests. [Packing](KimPark42/Packing.lean) defines the tests, [PackedDigits](KimPark42/PackedDigits.lean) and [PackedMultiply](KimPark42/PackedMultiply.lean) justify the encoding. Closed arithmetic is verified by kernel reduction.
3. [Kernel](KimPark42/Kernel.lean) describes an analytic function with hypotheses. The construction in [Bend](KimPark42/Bend.lean) discharges them for the specific finite data. The induction supplies the earlier bounds required by that construction. There is no assumed analytic continuation of an infinite counting series.
4. The two traces over the real cut are distinct boundary values of one continuous function on the logarithmic rectangle. The bottom edge represents the upper trace. Only boundary continuity is required at the tangency. The coefficient extraction uses a strictly smaller circle inside the original disk.

## 3. Rebuild offline

Use Python 3.12, Lean 4.35.0 and an existing build of Mathlib and its dependencies matching [lake-manifest.json](lake-manifest.json). Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The repository contains project sources, with no toolchain or dependency binaries. Select the actual installed Lean binary to avoid automatic installation by a toolchain manager. The packages directory is the parent of the `mathlib`, `batteries` and other package folders.

Run the commands below from this directory, substituting paths on the reviewing machine. 

```text
python check.py --lean "/path/to/bin/lean" --packages "/path/to/.lake/packages" --jobs 2 --out ".check/review"
python replay.py --lean "/path/to/bin/lean" --packages "/path/to/.lake/packages" --build ".check/review"
```

On Windows the executable ends in `lean.exe`. For a memory-constrained machine use `--jobs 1`. Use a fresh output directory each time. The build script sets its own Lean import path, excluding old project object files. It checks the Lean version and reads dependency paths from the manifest. Verify the installed package revisions independently if using a shared cache. The recorded build used [check.py](check.py), with 37 local modules and 63 axiom reports.

[replay.py](replay.py) needs `leanexport`, `leanchecker` and `nanoda_bin` alongside the specified Lean executable or on PATH. Select `--checker lean` or `--checker nanoda` for one replay. Allow additional space for the 374 MB export and compiled files. From the folder containing the export and configuration, run

```text
nanoda_bin nanoda.json
leanchecker --from-export KimPark42.ndjson
```

The [recorded replay](verification/replay.txt) shows both theorem types and the permitted axioms. Nanoda suppresses proof bodies in its display. The underscore printed there is a formatting convention. Its checker processed 51,261 declarations including dependencies. The export SHA-256 in the log identifies the file that both checkers inspected. Source rebuilds may produce different output bytes. Inspect the theorem types and actual checker results on each run.

## 4. Optional arithmetic checks and paper

These checks use the Python standard library. They can run separately from Lean.

```text
python graft.py
python certificate.py
python finite.py
python crosscheck.py
```

[Grafting](graft.py) constructs tree and forest representatives directly. Removing a nonroot leaf from any nonsingleton tree proves that one of the attempted additions can generate it. A forest can also gain a singleton component. Sorting erases colour names and orders, while preserving multiplicities. The script compares the resulting counts against the recurrence only after it has generated the classes.

[The rational checks](certificate.py) use fractions and geometric bounds on exponential remainders. [The recurrence](finite.py) and [the product expansion](crosscheck.py) agree on 1,024 forest and 1,024 tree entries in each of seven tables. Agreement provides an additional test of the implementation. No output from these scripts is an input to the Lean theorem.

Rebuild the paper using `tectonic --only-cached --outdir output/pdf KimPark42.tex` with the required TeX resources already cached. The PDF is provided for readers without those resources.
