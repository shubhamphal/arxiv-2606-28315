# arxiv-2606-28315

Lean 4 formalization answering the uniform exponential growth question of
Enrico Iurlano and Gunther R. Raidl
([arXiv:2606.28315](https://arxiv.org/abs/2606.28315), Section 4; *Journal of
Combinatorial Designs*, 2026, doi:10.1002/jcd.70050) for uniformly
reflection-symmetric frequency rectangles `FR(k * n, n; k)` (`URS(n, k)`),
together with quasipolynomial and projective upper bounds, row-simple URS
spectra, group-induced rigidity and nonexistence theorems, exact and asymptotic
minimal reflection-asymmetry bounds, and enumeration of row-simple URS
families.

## Main Results

Let `IsFreqRect A k` denote a frequency rectangle of size `(k * n) x n` over
`Fin n` with uniform row multiplicity `1` and uniform column multiplicity `k`,
let `IsURS A k` require pairwise reflection symmetry
`bivariateFreq A j1 j2 p q = bivariateFreq A j1 j2 q p` for all columns
`j1, j2` and symbols `p, q`, and let `minOddURS n` and `minOddURSSimp n` denote
the minimal odd multiplicities `k` admitting a `URS(n, k)` and a row-simple
`URS(n, k)` respectively. All declarations live in namespace `Arxiv260628315`
in [`Arxiv260628315.lean`](Arxiv260628315.lean) (23 public definitions on lines
64--238 and 15 exported theorems on lines 633--9002):

1. **Structural calculus and quasipolynomial balanced 1-factorizations (`QBF`)**:
   - [`isURS_characterization_and_operations`](Arxiv260628315.lean#L633)
     (Theorem 2.1): column-pair symmetry, row-stacking closure, even-`k`
     realization by transpose pairing, strength-2 PSCA implication, odd-`n`
     odd-`k` impossibility, Kronecker product closure, and threshold
     submultiplicativity.
   - [`isQBF_iff_idStacked_and_closure`](Arxiv260628315.lean#L1487)
     (Theorem 2.3): identity-stacking equivalence between `QBF(2m, r)` and
     `URS(2m, r)`, strict separation from hyperfactorizations (`r = 2` vs
     `r = 6` at `n = 6`), odd-`m` obstruction `r != 1`, and recursive
     doubling, `+2` padding (`r' = (2m - 1) r`), and tensor-product closures.
2. **Uniform exponential, quasipolynomial, and projective upper bounds**:
   - [`kurs_uniform_exponential_bound`](Arxiv260628315.lean#L2240)
     (Theorem 3.3): answers Section 4 of arXiv:2606.28315 in the affirmative by
     establishing an absolute constant `C > 1` (specifically `C = sqrt 3`, via
     `minOddURS n <= minOddURSSimp n <= 3 ^ (n / 2)`) with
     `(minOddURS n : Real) <= C ^ n` for every even `n >= 2`.
   - [`minOddURS_quasipolynomial_and_popcount_bounds`](Arxiv260628315.lean#L2049)
     (Theorem 3.1) and
     [`minOddURS_subexponential_and_stretched_limit`](Arxiv260628315.lean#L2190)
     (Theorem 3.2): strengthens the exponential bound to
     `minOddURS (2 * m) <= qbfMulBound m <= qbfBinBound m`, exact popcount-1
     (`qbfMulBound (2 ^ s) = 1`) and popcount-2 (`qbfMulBound (2 ^ s + 1) =
     2 ^ s`, giving `minOddURS (2^(s+1) + 2) <= 2^s`) evaluations, and
     stretched-exponential vanishing `log(minOddURS(2m)) / (2m)^alpha -> 0` for
     every real `alpha > 0`.
   - [`minOddURS_projective_quadratic_bound`](Arxiv260628315.lean#L2789)
     (Theorem 3.4): proves `minOddURS (q + 1) <= q * (q - 1) / 2` for every odd
     prime power `q >= 3` via the generously transitive action of `PSL_2(F_q)`
     on `P^1(F_q)` (improving on `qbfMulBound` on infinitely many orders such
     as `n = 28, 30, 44, 60, 108, 332`).
3. **Row-simple URS duality, dihedral coset surgery, and odd spectra**:
   - [`simpleURS_duality_even_and_pow2_iff`](Arxiv260628315.lean#L3191)
     (Theorem 4.1) and
     [`simpleURS_odd_quasipolynomial_and_spectrum`](Arxiv260628315.lean#L5604)
     (Theorem 4.2): range `1 <= k <= (n - 1)!`, complementation
     `k <-> (n - 1)! - k`, full even-`k` spectrum, exact `k = 1`
     characterization `n = 1` or `n = 2^s`, dihedral coset surgery
     `minOddURSSimp (2m) <= (2m - 1) * r` from any `QBF(2m, r)`, concrete
     thresholds (including `minOddURSSimp 6 = 3` with full odd spectrum
     `[3, 117]` and `minOddURSSimp 10 <= 119` with full odd spectrum
     `[119, 362761]`), and complete-interval realization on
     `[k_0, (n - 1)! - k_0]`.
4. **Rigidity and nonexistence of group-induced URS designs**:
   - [`urs_unit_group_rigidity_and_exact_count`](Arxiv260628315.lean#L6182)
     (Theorem 5.1): Boolean group rigidity at `k = 1`, exact threshold
     `minOddURS n = 1 <-> n = 2^s` (even `n >= 2`), and exact reduced count
     `|GL_s(F_2)| / 2^s` for `s >= 1`.
   - [`groupInduced_lambda_two_odd_rigidity_and_even_breakdown`](Arxiv260628315.lean#L6947)
     (Theorem 5.2) and
     [`groupInduced_odd_two_mod_four_impossible`](Arxiv260628315.lean#L6985)
     (Theorem 5.3): for regular group actions `|G| = 2n`, classifies odd-`n`
     realizations as generalized dihedral groups `Dih(A)` over abelian groups of
     odd order, constructs non-generalized-dihedral counterexamples of order
     `2^(s+1)` for every `s >= 4` (with `n = 2, 4` still rigid), and proves via
     Cauchy involutions and Burnside transfer that no subgroup `G <= S_n` of
     order `k * n` with odd `k` induces a URS whenever `n = 2 (mod 4)`
     (`n >= 6`).
5. **Minimal reflection asymmetry and row-simple URS enumeration**:
   - [`minURSDeviation_zero_iff_and_phase_transition`](Arxiv260628315.lean#L7243)
     (Theorem 6.1),
     [`minURSDeviation_odd_eulerian_and_separation`](Arxiv260628315.lean#L8131)
     (Theorem 6.2), and
     [`minURSDeviation_intercalate_cayley_and_even_bounds`](Arxiv260628315.lean#L8493)
     (Theorem 6.3): parity, subadditivity, exact vanishing criterion, universal
     odd floor `3 * C(n, 2)`, strengthened `k = 1` floors for `n = 1 (mod 4)`
     and `n = 2 (mod 4)`, exact values `Delta*(3, k) = 9` (all odd `k`),
     `Delta*(5, 1) = 42`, and `Delta*(5, k) = 30` (all odd `k >= 3`),
     intercalate duality `Delta(A) + 2 * I(A) = n * C(n, 2)`, exact Cayley
     formula with sharp non-Boolean floor `n^3 / 8` (attained by `D_8`), and
     `24 <= Delta*(6, 1) <= 36`.
   - [`simpleURS_enumeration_and_entropy_bounds`](Arxiv260628315.lean#L9002)
     (Theorem 7.1): exact `(n = 2)` and `(n = 4)` counts, `(n = 6, k = 3)`
     lower bound `3600`, even-`k` pairing lower bound `C(n! / 2, k * n / 2)`,
     total count `>= 2^(n! / 2)` (so `log_2 |U(n)| / n! >= 1 / 2`), and strict
     hypergraph and sub-trivial upper bounds (`|U(n)| <= 2^(n! - n + 1)`).

Open problems remaining beyond these results -- including whether a uniform
polynomial bound `minOddURS n <= n^C` holds for all even `n >= 2`, the exact
values of `minOddURS 10`, `minOddURS 14`, `minOddURSSimp 10`, and
`minURSDeviation 6 1`, and sharp asymptotics for `log_2 |allSimpleURSSets n|`
-- are summarized in Section 8.2 of
[`paper/arxiv_2606_28315.pdf`](paper/arxiv_2606_28315.pdf).

## Repository Layout

- `Arxiv260628315.lean` -- self-contained definitions, auxiliary lemmas, and
  proofs of all 15 exported theorems (zero `sorry`, zero custom axioms, default
  200,000 heartbeats, 3 Mathlib imports).
- `Challenge.lean` and `Solution.lean` -- comparator challenge/solution harness
  paired with `comparator.json` (all 15 theorem names, standard axioms
  `propext`, `Quot.sound`, `Classical.choice`).
- `paper/arxiv_2606_28315.tex` and `paper/arxiv_2606_28315.pdf` -- 28-page AMS
  companion paper.
- `formalization.yaml` -- Palomar `v0.4` metadata and line-exact declaration
  alignment.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib4 `v4.35.0-rc2`.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Arxiv260628315.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
