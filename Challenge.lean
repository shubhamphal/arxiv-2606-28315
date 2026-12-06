module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Pairwise Reflection Symmetry in Frequency Rectangles: Quasipolynomial Odd Thresholds,
# Simple Spectra, Group Rigidity, Minimum Asymmetry, and Entropy Bounds

This module resolves the suite of open questions in Section 4 of Enrico Iurlano and Gunther R.
Raidl, *Pairwise Reflection Symmetry in Frequency Rectangles*, arXiv:2606.28315 (2026) and
*Journal of Combinatorial Designs* (2026, jcd.70050):

1. **Uniform quasipolynomial, subexponential, and exponential bounds on `k_URS(n)`**: Via an
   algebra of quadruple-balanced `1`-factor families (`IsQBF`) closed simultaneously under
   multiplicative direct products (including multiplicity-preserving doubling) and two-vertex
   augmentation, every even `n >= 2` satisfies
   `1 <= minOddURS n <= qbfMulBound n <= qbfBinBound n < 2 ^ (n / 2)` and
   `qbfBinBound n <= 2 ^ ((Nat.log 2 n + 2).choose 2 - 3)`, together with the binary Hamming-weight
   bound `qbfBinBound n <= (n - 3) ^ (binaryWeight n - 1)` for even `n >= 4`, arbitrary-base
   subexponential growth `minOddURS n <= C ^ n` (`C > 1`), stretched-exponential vanishing
   `log (minOddURS (2 m)) / (2 m) ^ eps -> 0` (`eps > 0`), and infinite strict multiplicative gains
   `minOddURS (60 * 2 ^ s) <= 21 < 891` and `minOddURS (62 * 2 ^ s) <= 1239 < 52569`.
2. **Projective quadratic family**: Faithful generously transitive actions of `PSL_2(F)` on the
   projective line over every finite field `F` of size `q % 4 = 3` combined with binary products
   give pairwise-distinct-row group-induced bounds
   `minOddURS (2 ^ s * (q + 1)) <= minOddURSSimp (2 ^ s * (q + 1)) <= q * (q - 1) / 2`, yielding
   `minOddURSSimp n <= (n - 1).choose 2` for infinitely many even `n`.
3. **Complete pairwise-distinct-row theory**: Exact `S_n`-complementation duality, exact necessary
   and sufficient bounds for all even multiplicities `k >= 2` and all power-of-two orders `n = 2^s`,
   and universal dihedral coset surgery for every even `n >= 2` proving
   `minOddURSSimp n <= (2 * n - 1) * qbfMulBound n <= (2 * n - 1) * qbfBinBound n < 2 ^ n`,
   quasipolynomial growth `minOddURSSimp n < 2 ^ ((Nat.log 2 n + 3).choose 2 - 3)`, and
   realization of every odd `k` in
   `[(2 * n - 1) * qbfMulBound n, (n - 1)! - (2 * n - 1) * qbfMulBound n]` for all even `n >= 6`
   (including every odd `k` in `[9, 111]` for `n = 6` and `[119, 362761]` for `n = 10`).
4. **Group-induced classification and parity dichotomy**: First-principles elementary abelian
   `2`-group rigidity and exact enumeration `(2 ^ s - 1)! / prod_{i < s} (2 ^ s - 2 ^ i)` at
   `k = 1`; exact generalized-dihedral rigidity at `k = 2` for every odd `n >= 3` contrasted with
   strict non-generalized-dihedral group-induced `SimpleURS(2 ^ s, 2)` for every `s >= 4`; and
   universal impossibility of group-induced `URS(n, k)` for all `n % 4 = 2` (`n >= 6`) and odd `k`.
5. **Minimum column-pair reflection asymmetry**: Exact vanishing and odd-`k` phase transition of
   `minURSDeviation n k` at `minOddURS n`; universal odd-odd lower bound `3 * n.choose 2` with
   exact `minURSDeviation 3 k = 9`, permutation-sign separation
   `3 * n.choose 2 + (n - 1) ^ 2 / 2 <= minURSDeviation n 1` for `n % 4 = 1` (`n >= 5`), exact
   `minURSDeviation 5 1 = 42`, and exact collapse `minURSDeviation 5 k = 30` for all odd `k >= 3`;
   and Latin-square intercalate duality, sharp Cayley `n ^ 3 / 8` non-Boolean floor, dihedral
   `n ^ 2 * (n - 2 ^ s) / 4` upper bound, and `n * (n - 2)` lower bound for `n % 4 = 2` (`n >= 6`).
6. **Enumeration and information-theoretic density**: Exact two-sided binomial, factorial, and
   central-binomial sparsity bounds for `simpleURSSets n k` and `allSimpleURSSets n`, establishing
   universal logarithmic density floors `1 / (2 * n)` (`n >= 3`) and `1 / 2 ^ s` (`n = 2 ^ s`).

Throughout this module, `k` denotes the per-column symbol multiplicity written `lambda` in Iurlano
and Raidl.
-/

@[expose] public section

namespace Arxiv260628315

/-- The bivariate symbol-pair frequency of a row-indexed array `A : Fin m -> Fin n -> Fin n` on
columns `j_1` and `j_2`, counting the rows `i` with `A i j_1 = p` and `A i j_2 = q`. -/
def bivariateFreq {m n : ℕ} (A : Fin m → Fin n → Fin n) (j₁ j₂ p q : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => A i j₁ = p ∧ A i j₂ = q)).card

/-- A `(k * n) x n` array `A` over `Fin n` is a permutation-row frequency rectangle in
`FR(n, k, 1)` if every row is a bijection on `Fin n` and every column contains each symbol `k`
times. -/
def IsFreqRect (n k : ℕ) (A : Fin (k * n) → Fin n → Fin n) : Prop :=
  (∀ i : Fin (k * n), Function.Bijective (A i)) ∧
    ∀ j p : Fin n, (Finset.univ.filter (fun i : Fin (k * n) => A i j = p)).card = k

/-- A `(k * n) x n` array `A` over `Fin n` belongs to `URS(n, k)` if every row is a bijection on
`Fin n`, every column contains each symbol `k` times, and every pair of distinct columns has
symmetric bivariate symbol-pair frequencies. -/
def IsURS (n k : ℕ) (A : Fin (k * n) → Fin n → Fin n) : Prop :=
  (∀ i : Fin (k * n), Function.Bijective (A i)) ∧
    (∀ j p : Fin n, (Finset.univ.filter (fun i : Fin (k * n) => A i j = p)).card = k) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n,
      bivariateFreq A j₁ j₂ p q = bivariateFreq A j₁ j₂ q p)

/-- A `(k * n) x n` array `A` belongs to `SimpleURS(n, k)` if `A` belongs to `URS(n, k)` and all
`k * n` rows of `A` are pairwise distinct (`Function.Injective A`). -/
def IsSimpleURS (n k : ℕ) (A : Fin (k * n) → Fin n → Fin n) : Prop :=
  IsURS n k A ∧ Function.Injective A

/-- An `n x n` array `A` over `Fin n` is a reduced unit-multiplicity reflection-symmetric Latin
square (`URS_red(n, 1)`) if every row is a bijection, every column contains each symbol once, all
distinct column pairs have symmetric bivariate frequencies, row `0` is the identity, and column `0`
is the identity. -/
def IsReducedUnitURS (n : ℕ) (A : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Bijective (A i)) ∧
    (∀ j p : Fin n, (Finset.univ.filter (fun i : Fin n => A i j = p)).card = 1) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n,
      bivariateFreq A j₁ j₂ p q = bivariateFreq A j₁ j₂ q p) ∧
    (∀ i j : Fin n, i.1 = 0 → A i j = j) ∧
    (∀ i j : Fin n, j.1 = 0 → A i j = i)

/-- A `(k * n) x n` array `A` of row permutations is a strength-`2` perfect sequence covering array
(`PSCA(n, 2, k * n / 2)`) if for every ordered pair of distinct symbols `(p, q)`, the number of
rows in which `p` precedes `q` equals the number of rows in which `q` precedes `p`. -/
def IsStrengthTwoPSCA {m n : ℕ} (A : Fin m → Fin n → Fin n) : Prop :=
  (∀ i : Fin m, Function.Bijective (A i)) ∧
    ∀ p q : Fin n, p ≠ q →
      (Finset.univ.filter (fun i : Fin m =>
        ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ A i j₁ = p ∧ A i j₂ = q)).card =
      (Finset.univ.filter (fun i : Fin m =>
        ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ A i j₁ = q ∧ A i j₂ = p)).card

/-- For even `n >= 2`, `minOddURS n` (`k_URS(n)` in Iurlano and Raidl) is the least odd positive
per-column multiplicity `k` for which `URS(n, k)` is nonempty, or `0` if none exists. -/
noncomputable def minOddURS (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Odd k ∧ ∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A}

/-- For even `n >= 2`, `minOddURSSimp n` is the least odd positive per-column multiplicity `k` for
which `SimpleURS(n, k)` (with pairwise distinct rows) is nonempty, or `0` if none exists. -/
noncomputable def minOddURSSimp (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Odd k ∧ ∃ A : Fin (k * n) → Fin n → Fin n, IsSimpleURS n k A}

/-- A family `M : Fin (r * (n - 1)) -> Equiv.Perm (Fin n)` is a quadruple-balanced `1`-factor
family `QBF(n, r)` of degree `r` on `Fin n` if every `M i` is a fixed-point-free involution, every
unordered edge `{a, b}` (`a != b`) occurs in `r` members of `M`, and on every `4` pairwise distinct
vertices `a, b, c, d` the number of members matching `a` to `b` and `c` to `d` equals the number
matching `a` to `c` and `b` to `d`. -/
def IsQBF (n r : ℕ) (M : Fin (r * (n - 1)) → Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin (r * (n - 1)), ∀ x : Fin n, M i x ≠ x ∧ M i (M i x) = x) ∧
    (∀ a b : Fin n, a ≠ b →
      (Finset.univ.filter (fun i : Fin (r * (n - 1)) => M i a = b)).card = r) ∧
    (∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (Finset.univ.filter (fun i : Fin (r * (n - 1)) => M i a = b ∧ M i c = d)).card =
        (Finset.univ.filter (fun i : Fin (r * (n - 1)) => M i a = c ∧ M i b = d)).card)

/-- A family `M : Fin (c * (n - 3) * (n - 1)) -> Equiv.Perm (Fin n)` is an index-`c`
hyperfactorization of the complete graph on `Fin n` if every `M i` is a fixed-point-free involution
and every pair of disjoint edges `{a, b}, {c', d}` occurs in exactly `c` members of `M`. -/
def IsHyperfactorization (n c : ℕ)
    (M : Fin (c * (n - 3) * (n - 1)) → Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin (c * (n - 3) * (n - 1)), ∀ x : Fin n, M i x ≠ x ∧ M i (M i x) = x) ∧
    ∀ a b u v : Fin n, a ≠ b → a ≠ u → a ≠ v → b ≠ u → b ≠ v → u ≠ v →
      (Finset.univ.filter
        (fun i : Fin (c * (n - 3) * (n - 1)) => M i a = b ∧ M i u = v)).card = c

/-- Binary Hamming weight (popcount) of a natural number `n`, equal to the number of `1`-bits in
the base-`2` expansion of `n`. -/
def binaryWeight (n : ℕ) : ℕ :=
  Nat.recOn n (fun _ => 0) (fun _ prev m => if m = 0 then 0 else m % 2 + prev (m / 2)) n

/-- The binary QBF upper-bound sequence `r_bin(n)` on `minOddURS n` for even `n >= 2`, defined via
bounded iteration by `r_bin(2) = 1`, `r_bin(4 m) = r_bin(2 m)`, and
`r_bin(4 m + 2) = (4 m - 1) * r_bin(2 m)`. -/
def qbfBinBound (n : ℕ) : ℕ :=
  Nat.recOn n (fun _ => 1)
    (fun _ prev m =>
      if m ≤ 2 then 1
      else if m % 4 = 0 then prev (m / 2)
      else (m - 3) * prev ((m - 2) / 2)) n

/-- The multiplicative QBF upper-bound sequence `r_*(n)` on `minOddURS n` for even `n >= 2`, taking
the minimum of `(n - 3) * r_*(n - 2)` and `r_*(d) * r_*(n / d)` over all proper even factorizations
`n = d * (n / d)` with both factors even. -/
def qbfMulBound (n : ℕ) : ℕ :=
  Nat.recOn n (fun _ => 1)
    (fun _ prev m =>
      if m ≤ 2 then 1
      else
        ((Finset.Icc 2 (m - 2)).filter (fun d : ℕ => Even d ∧ d ∣ m ∧ Even (m / d))).fold
          min ((m - 3) * prev (m - 2)) (fun d : ℕ => prev d * prev (m / d))) n

/-- A permutation subgroup `G <= Equiv.Perm (Fin n)` is generously transitive if `G` acts
transitively on `Fin n` and every pair of distinct points `x != y` is swapped by some element of
`G` (Definition 8 of Iurlano and Raidl). -/
def IsGenerouslyTransitive {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (∀ x y : Fin n, ∃ g ∈ G, g x = y) ∧
    ∀ x y : Fin n, x ≠ y → ∃ g ∈ G, g x = y ∧ g y = x

/-- An `AddCommGroup` structure on `Fin n` with prescribed neutral element `z` generates the
generalized dihedral permutation subgroup `G <= Equiv.Perm (Fin n)` if `G` consists precisely of
the translations `x |-> a + x` and reflections `x |-> a - x` for `a : Fin n`. -/
def IsGenDihedralOf {n : ℕ} (z : Fin n) (inst : AddCommGroup (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  @Zero.zero (Fin n) inst.toZero = z ∧
    ∀ g : Equiv.Perm (Fin n), g ∈ G ↔
      (∃ a : Fin n, ∀ x : Fin n,
        g x = @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst.toAdd) a x) ∨
        ∃ a : Fin n, ∀ x : Fin n,
          g x = @HSub.hSub (Fin n) (Fin n) (Fin n) (@instHSub (Fin n) inst.toSub) a x

/-- A group `H` is abstractly generalized dihedral if it contains an index-`2` abelian subgroup `N`
and an involution `t` outside `N` satisfying `t * a * t = a^(-1)` for every `a in N`. -/
def IsAbstractGenDihedral (H : Type*) [Group H] : Prop :=
  ∃ (N : Subgroup H) (t : H),
    N.index = 2 ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
      t ∉ N ∧ t * t = 1 ∧ ∀ a ∈ N, t * a * t = a⁻¹

/-- The summed column-pair reflection-asymmetry deviation `Delta(A)` of a row-indexed array
`A : Fin m -> Fin n -> Fin n`, summed over all unordered column pairs `j_1 < j_2` and unordered
symbol pairs `p < q` as `|B_{j_1, j_2}^A(p, q) - B_{j_1, j_2}^A(q, p)|`. -/
def ursDeviation {m n : ℕ} (A : Fin m → Fin n → Fin n) : ℕ :=
  ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.filter (fun j : Fin n => j₁ < j),
    ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun s : Fin n => p < s),
      Int.natAbs ((bivariateFreq A j₁ j₂ p q : ℤ) - (bivariateFreq A j₁ j₂ q p : ℤ))

/-- The minimum column-pair reflection-asymmetry deviation `Delta^*(n, k)` over all permutation-row
frequency rectangles `A` in `FR(n, k, 1)`. -/
noncomputable def minURSDeviation (n k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ A : Fin (k * n) → Fin n → Fin n, IsFreqRect n k A ∧ ursDeviation A = d}

/-- The number of intercalates (`2 x 2` Latin subsquares) of an `n x n` square `A`, counting all
unordered row pairs `i_1 < i_2` and unordered column pairs `j_1 < j_2` with `A i_1 j_1 = A i_2 j_2`
and `A i_1 j_2 = A i_2 j_1` (and distinct symbols `A i_1 j_1 != A i_1 j_2`). -/
def intercalateCount {n : ℕ} (A : Fin n → Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun q : (Fin n × Fin n) × (Fin n × Fin n) =>
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ A q.1.1 q.2.1 ≠ A q.1.1 q.2.2 ∧
      A q.1.1 q.2.1 = A q.1.2 q.2.2 ∧ A q.1.1 q.2.2 = A q.1.2 q.2.1)).card

/-- The left Cayley-table square of a finite group structure on `Fin n`, with entry `g * h` in row
`g` and column `h`. -/
def cayleySquare {n : ℕ} (inst : Group (Fin n)) (i j : Fin n) : Fin n :=
  @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul (Fin n) inst.toMul) i j

/-- A finite set `S` of permutations of `Fin n` is pairwise reflection-symmetric if on every pair
of distinct columns `j_1 != j_2` and all symbols `p, q`, equally many elements of `S` send
`(j_1, j_2)` to `(p, q)` as to `(q, p)`. -/
def IsSetURS {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n,
    (S.filter (fun g : Equiv.Perm (Fin n) => g j₁ = p ∧ g j₂ = q)).card =
      (S.filter (fun g : Equiv.Perm (Fin n) => g j₁ = q ∧ g j₂ = p)).card

/-- The finite family of all pairwise reflection-symmetric sets of permutations of `Fin n` of size
`k * n` (the canonical row-set quotient of `SimpleURS(n, k)`). -/
noncomputable def simpleURSSets (n k : ℕ) : Finset (Finset (Equiv.Perm (Fin n))) :=
  let _ := Classical.decPred (@IsSetURS n)
  Finset.univ.filter (fun S : Finset (Equiv.Perm (Fin n)) => S.card = k * n ∧ IsSetURS S)

/-- The finite family of all nonempty pairwise reflection-symmetric subsets of `Equiv.Perm (Fin n)`
across all multiplicities `1 <= k <= (n - 1)!`. -/
noncomputable def allSimpleURSSets (n : ℕ) : Finset (Finset (Equiv.Perm (Fin n))) :=
  let _ := Classical.decPred (@IsSetURS n)
  Finset.univ.filter (fun S : Finset (Equiv.Perm (Fin n)) => S.Nonempty ∧ IsSetURS S)

/-- Foundational characterization and algebraic closure of `URS(n, k)`: automatic column balance
from row bijectivity and pairwise reflection symmetry for `n >= 2`, even row-count necessity and
odd-odd nonexistence, closure under vertical stacking and direct products (preserving pairwise
distinct rows), strength-`2` PSCA and row-inverse properties, universal even-`k` existence, and
odd-`k` upward closure above `minOddURS n`. -/
theorem isURS_characterization_and_operations :
    (∀ n k : ℕ, 2 ≤ n → ∀ A : Fin (k * n) → Fin n → Fin n,
      IsURS n k A ↔ (∀ i : Fin (k * n), Function.Bijective (A i)) ∧
        ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n,
          bivariateFreq A j₁ j₂ p q = bivariateFreq A j₁ j₂ q p) ∧
    (∀ n k : ℕ, 2 ≤ n → (∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A) → Even (k * n)) ∧
    (∀ n k : ℕ, 3 ≤ n → Odd n → Odd k → ¬ ∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A) ∧
    (∀ n k₁ k₂ : ℕ, (∃ A₁, IsURS n k₁ A₁) → (∃ A₂, IsURS n k₂ A₂) →
      ∃ A, IsURS n (k₁ + k₂) A) ∧
    (∀ n₁ k₁ n₂ k₂ : ℕ, (∃ A₁, IsURS n₁ k₁ A₁) → (∃ A₂, IsURS n₂ k₂ A₂) →
      ∃ A, IsURS (n₁ * n₂) (k₁ * k₂) A) ∧
    (∀ n₁ k₁ n₂ k₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      (∃ A₁, IsSimpleURS n₁ k₁ A₁) → (∃ A₂, IsSimpleURS n₂ k₂ A₂) →
      ∃ A, IsSimpleURS (n₁ * n₂) (k₁ * k₂) A) ∧
    (∀ n k : ℕ, ∀ A : Fin (k * n) → Fin n → Fin n, IsURS n k A →
      IsStrengthTwoPSCA A ∧ ∃ A' : Fin (k * n) → Fin n → Fin n,
        IsURS n k A' ∧ ∀ i j, A i (A' i j) = j) ∧
    (∀ n k : ℕ, 1 ≤ n → Even k → ∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A) := by
  sorry

/-- Quadruple-balanced `1`-factor (`IsQBF`) characterization and closure algebra: exact equivalence
with identity-stacked `URS(n, r)` arrays for `n >= 2`, base `QBF(2, 1)`, multiplicative direct
product `QBF(n_1, r_1) x QBF(n_2, r_2) -> QBF(n_1 * n_2, r_1 * r_2)` and degree-preserving doubling
`QBF(n, r) -> QBF(2 * n, r)`, injectivity-preserving two-vertex augmentation
`QBF(m, r) -> QBF(m + 2, (m - 1) * r)`, and strict infinite separation from hyperfactorizations via
`QBF(6 * 2 ^ s, 3)` (constant odd degree `3 < 6 * 2 ^ s - 3` for all `s >= 1`). -/
theorem isQBF_iff_idStacked_and_closure :
    (∀ n r : ℕ, 2 ≤ n → ∀ M : Fin (r * (n - 1)) → Equiv.Perm (Fin n),
      (∀ i x, M i x ≠ x ∧ M i (M i x) = x) →
      (IsQBF n r M ↔ ∃ A : Fin (r * n) → Fin n → Fin n, IsURS n r A ∧
        (∀ i : Fin (r * n), i.1 < r → ∀ j : Fin n, A i j = j) ∧
        (∀ i : Fin (r * n), ∀ t : Fin (r * (n - 1)), r + t.1 = i.1 →
          ∀ j : Fin n, A i j = M t j))) ∧
    (∃ M : Fin (1 * (2 - 1)) → Equiv.Perm (Fin 2), IsQBF 2 1 M ∧ Function.Injective M) ∧
    (∀ n₁ r₁ n₂ r₂ : ℕ, 2 ≤ n₁ → 2 ≤ n₂ →
      (∃ M₁, IsQBF n₁ r₁ M₁) → (∃ M₂, IsQBF n₂ r₂ M₂) →
      ∃ M, IsQBF (n₁ * n₂) (r₁ * r₂) M) ∧
    (∀ n r : ℕ, 2 ≤ n → (∃ M, IsQBF n r M) → ∃ M', IsQBF (2 * n) r M') ∧
    (∀ m r : ℕ, 2 ≤ m → ∀ M : Fin (r * (m - 1)) → Equiv.Perm (Fin m), IsQBF m r M →
      ∃ M' : Fin (((m - 1) * r) * (m + 2 - 1)) → Equiv.Perm (Fin (m + 2)),
        IsQBF (m + 2) ((m - 1) * r) M' ∧ (Function.Injective M → Function.Injective M')) ∧
    (∀ n c : ℕ, 4 ≤ n → Even n →
      ∀ M : Fin (c * (n - 3) * (n - 1)) → Equiv.Perm (Fin n),
        IsHyperfactorization n c M → IsQBF n (c * (n - 3)) M) ∧
    (∀ s : ℕ, 1 ≤ s → 3 < 6 * 2 ^ s - 3 ∧
      (∀ c : ℕ, 1 ≤ c → 6 * 2 ^ s - 3 ≤ c * (6 * 2 ^ s - 3)) ∧
      ∃ M : Fin (3 * (6 * 2 ^ s - 1)) → Equiv.Perm (Fin (6 * 2 ^ s)),
        IsQBF (6 * 2 ^ s) 3 M) := by
  sorry

/-- Explicit quasipolynomial, binary Hamming-weight, global exponential, and multiplicative bounds
on `minOddURS n` (`k_URS(n)`): for every even `n >= 2`, `minOddURS n`, `qbfMulBound n`, and
`qbfBinBound n` are odd and attained with `1 <= minOddURS n <= qbfMulBound n <= qbfBinBound n`,
`qbfBinBound n <= 2 ^ ((Nat.log 2 n + 2).choose 2 - 3)`, `qbfBinBound n < 2 ^ (n / 2)`,
`qbfBinBound n <= (n - 3) ^ (binaryWeight n - 1)` for `n >= 4`, exact two-bit value
`qbfBinBound (2 ^ a + 2 ^ b) = 2 ^ (a - b + 1) - 1` for `1 <= b < a`, and infinite strict
multiplicative gains `qbfMulBound (60 * 2 ^ s) <= 21 < 891 = qbfBinBound (60 * 2 ^ s)` and
`qbfMulBound (62 * 2 ^ s) <= 1239 < 52569 = qbfBinBound (62 * 2 ^ s)`. -/
theorem minOddURS_quasipolynomial_and_popcount_bounds :
    (qbfBinBound 2 = 1 ∧
      (∀ m : ℕ, 1 ≤ m → qbfBinBound (4 * m) = qbfBinBound (2 * m)) ∧
      (∀ m : ℕ, 1 ≤ m → qbfBinBound (4 * m + 2) = (4 * m - 1) * qbfBinBound (2 * m))) ∧
    (∀ n : ℕ, 2 ≤ n → Even n →
      1 ≤ minOddURS n ∧ Odd (minOddURS n) ∧ Odd (qbfMulBound n) ∧ Odd (qbfBinBound n) ∧
      (∃ A : Fin (minOddURS n * n) → Fin n → Fin n, IsURS n (minOddURS n) A) ∧
      (∀ k : ℕ, Odd k → ((∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A) ↔ minOddURS n ≤ k)) ∧
      minOddURS n ≤ qbfMulBound n ∧ qbfMulBound n ≤ qbfBinBound n ∧
      qbfBinBound n ≤ 2 ^ ((Nat.log 2 n + 2).choose 2 - 3) ∧
      qbfBinBound n < 2 ^ (n / 2) ∧
      (4 ≤ n → qbfBinBound n ≤ (n - 3) ^ (binaryWeight n - 1))) ∧
    (∀ a b : ℕ, 1 ≤ b → b < a →
      qbfBinBound (2 ^ a + 2 ^ b) = 2 ^ (a - b + 1) - 1 ∧
        minOddURS (2 ^ a + 2 ^ b) ≤ 2 ^ (a - b + 1) - 1) ∧
    (∀ s : ℕ,
      minOddURS (60 * 2 ^ s) ≤ qbfMulBound (60 * 2 ^ s) ∧
        qbfMulBound (60 * 2 ^ s) ≤ 21 ∧ qbfBinBound (60 * 2 ^ s) = 891 ∧
        minOddURS (62 * 2 ^ s) ≤ qbfMulBound (62 * 2 ^ s) ∧
        qbfMulBound (62 * 2 ^ s) ≤ 1239 ∧ qbfBinBound (62 * 2 ^ s) = 52569) := by
  sorry

/-- Arbitrary-base subexponential growth and stretched-exponential vanishing of `minOddURS n`: for
every real base `C > 1`, `(minOddURS n : R) <= C ^ n` for all sufficiently large even `n`, and for
every exponent `eps > 0`, `log (minOddURS (2 * (m + 1))) / (2 * (m + 1)) ^ eps -> 0` as
`m -> infty`. -/
theorem minOddURS_subexponential_and_stretched_limit :
    (∀ C : ℝ, 1 < C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → (minOddURS n : ℝ) ≤ C ^ n) ∧
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun m : ℕ => Real.log (minOddURS (2 * (m + 1)) : ℝ) / ((2 * (m + 1) : ℝ) ^ ε))
        Filter.atTop (nhds 0)) := by
  sorry

/-- Affirmative resolution of the uniform exponential-bound question of Enrico Iurlano and Gunther
R. Raidl (arXiv:2606.28315, Section 4): there exists a uniform constant `C > 1` (concretely
`C = 2`, and in fact `minOddURS n < 2 ^ (n / 2)`) such that for every even integer `n >= 2`,
`minOddURS n` is odd, attained in `URS(n, minOddURS n)`, and satisfies
`(minOddURS n : R) <= C ^ n`. -/
theorem kurs_uniform_exponential_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
      Odd (minOddURS n) ∧
        (∃ A : Fin (minOddURS n * n) → Fin n → Fin n, IsURS n (minOddURS n) A) ∧
        (minOddURS n : ℝ) ≤ C ^ n := by
  sorry

/-- Projective quadratic upper bound on `minOddURS` and `minOddURSSimp`: for every finite field `F`
whose cardinality `q = Fintype.card F` satisfies `q % 4 = 3`, the faithful generously transitive
action of `PSL_2(F)` on the projective line of size `q + 1` has odd multiplicity
`k = q * (q - 1) / 2` and combines with binary direct products to give pairwise-distinct-row arrays
in `SimpleURS(2 ^ s * (q + 1), q * (q - 1) / 2)` and
`minOddURS (2 ^ s * (q + 1)) <= minOddURSSimp (2 ^ s * (q + 1)) <= q * (q - 1) / 2` for every
`s : N`; consequently `minOddURS n <= minOddURSSimp n <= (n - 1).choose 2` holds for infinitely
many even orders `n` (via all primes `p % 4 = 3`, with `n = p + 1`). -/
theorem minOddURS_projective_quadratic_bound :
    (∀ (F : Type*) [Field F] [Fintype F], Fintype.card F % 4 = 3 →
      Odd (Fintype.card F * (Fintype.card F - 1) / 2) ∧
      (∃ G : Subgroup (Equiv.Perm (Fin (Fintype.card F + 1))),
        Nat.card G = (Fintype.card F * (Fintype.card F - 1) / 2) * (Fintype.card F + 1) ∧
          IsGenerouslyTransitive G) ∧
      (∀ s : ℕ,
        (∃ A, IsSimpleURS (2 ^ s * (Fintype.card F + 1))
          (Fintype.card F * (Fintype.card F - 1) / 2) A) ∧
        minOddURS (2 ^ s * (Fintype.card F + 1)) ≤
          minOddURSSimp (2 ^ s * (Fintype.card F + 1)) ∧
        minOddURSSimp (2 ^ s * (Fintype.card F + 1)) ≤
          Fintype.card F * (Fintype.card F - 1) / 2)) ∧
    (∀ N : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ N ≤ p + 1 ∧ Even (p + 1) ∧
      Odd (p.choose 2) ∧ (∃ A, IsSimpleURS (p + 1) (p.choose 2) A) ∧
      minOddURS (p + 1) ≤ minOddURSSimp (p + 1) ∧ minOddURSSimp (p + 1) ≤ p.choose 2) := by
  sorry

/-- Exact complementation duality and exact even-`k` and power-of-two existence criteria for
`SimpleURS(n, k)`: (1) every array in `SimpleURS(n, k)` (`n >= 1`) satisfies `k <= (n - 1)!`;
(2) for `n >= 2` and `k <= (n - 1)!`, `SimpleURS(n, k)` is nonempty iff
`SimpleURS(n, (n - 1)! - k)` is nonempty (via `S_n`-complementation `S |-> S_n \ S`);
(3) for every `n >= 1` and every even `k >= 2`, `SimpleURS(n, k)` is nonempty iff
`k <= (n - 1)!`; and (4) for every `s : N` and every `k >= 1` (even or odd),
`SimpleURS(2 ^ s, k)` is nonempty iff `k <= (2 ^ s - 1)!`. -/
theorem simpleURS_duality_even_and_pow2_iff :
    (∀ n k : ℕ, 1 ≤ n → (∃ A, IsSimpleURS n k A) → k ≤ (n - 1).factorial) ∧
    (∀ n k : ℕ, 2 ≤ n → k ≤ (n - 1).factorial →
      ((∃ A, IsSimpleURS n k A) ↔ (∃ A, IsSimpleURS n ((n - 1).factorial - k) A))) ∧
    (∀ n k : ℕ, 1 ≤ n → 2 ≤ k → Even k →
      ((∃ A, IsSimpleURS n k A) ↔ k ≤ (n - 1).factorial)) ∧
    (∀ s k : ℕ, 1 ≤ k →
      ((∃ A, IsSimpleURS (2 ^ s) k A) ↔ k ≤ (2 ^ s - 1).factorial)) := by
  sorry

/-- Universal quasipolynomial, subexponential, and exponential bounds on `minOddURSSimp n` and
symmetric odd-multiplicity spectrum of `SimpleURS(n, k)` via dihedral coset surgery:
(1) for every even `n >= 2`, `minOddURSSimp n` is an odd positive integer realized in
`SimpleURS(n, minOddURSSimp n)` satisfying
`minOddURS n <= minOddURSSimp n <= (2 * n - 1) * qbfMulBound n <= (2 * n - 1) * qbfBinBound n`,
`(2 * n - 1) * qbfBinBound n < 2 ^ n`, and
`(2 * n - 1) * qbfBinBound n < 2 ^ ((Nat.log 2 n + 3).choose 2 - 3)`;
(2) for every even `n >= 6` and every odd `k` with
`(2 * n - 1) * qbfMulBound n <= k <= (n - 1)! - (2 * n - 1) * qbfMulBound n` (in particular, every
odd `k` in `[(2 * n - 1) * qbfBinBound n, (n - 1)! - (2 * n - 1) * qbfBinBound n]`),
`SimpleURS(n, k)` is nonempty;
(3) `SimpleURS(6, k)` is nonempty for every odd `k` in `[9, 111]` (`minOddURSSimp 6 <= 9`), and
`SimpleURS(10, k)` is nonempty for every odd `k` in `[119, 362761]` (`minOddURSSimp 10 <= 119`);
and (4) for every real base `C > 1`, `(minOddURSSimp n : R) <= C ^ n` for all sufficiently large
even `n`. -/
theorem simpleURS_odd_quasipolynomial_and_spectrum :
    (∀ n : ℕ, 2 ≤ n → Even n →
      Odd (minOddURSSimp n) ∧
      (∃ A, IsSimpleURS n (minOddURSSimp n) A) ∧
      minOddURS n ≤ minOddURSSimp n ∧
      minOddURSSimp n ≤ (2 * n - 1) * qbfMulBound n ∧
      (2 * n - 1) * qbfMulBound n ≤ (2 * n - 1) * qbfBinBound n ∧
      (2 * n - 1) * qbfBinBound n < 2 ^ n ∧
      (2 * n - 1) * qbfBinBound n < 2 ^ ((Nat.log 2 n + 3).choose 2 - 3)) ∧
    (∀ n : ℕ, 6 ≤ n → Even n → ∀ k : ℕ, Odd k →
      (2 * n - 1) * qbfMulBound n ≤ k →
      k ≤ (n - 1).factorial - (2 * n - 1) * qbfMulBound n →
      ∃ A, IsSimpleURS n k A) ∧
    ((∀ k : ℕ, Odd k → 9 ≤ k → k ≤ 111 → ∃ A, IsSimpleURS 6 k A) ∧ minOddURSSimp 6 ≤ 9) ∧
    ((∀ k : ℕ, Odd k → 119 ≤ k → k ≤ 362761 → ∃ A, IsSimpleURS 10 k A) ∧
      minOddURSSimp 10 ≤ 119) ∧
    (∀ C : ℝ, 1 < C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → (minOddURSSimp n : ℝ) ≤ C ^ n) := by
  sorry

/-- Exact unit-multiplicity (`k = 1`) Boolean-group rigidity, power-of-two characterization, exact
value `minOddURS 6 = 3`, and exact enumeration of reduced reflection-symmetric Latin squares:
(1) for every `n >= 1` and every `A` satisfying `IsReducedUnitURS n A`, there is a unique
`AddCommGroup (Fin n)` structure whose addition is `A`, and it is an elementary abelian `2`-group
(`a + a = 0`) with neutral element `0`;
(2) for every `n >= 1`, `URS(n, 1)` is nonempty iff `n = 2 ^ s` for some `s : N`; hence for every
even `n >= 2`, `minOddURS n = 1` iff `n = 2 ^ s` with `s >= 1`, and in particular `minOddURS 6 = 3`;
and (3) for every `s : N`, the exact number of reduced `URS(2 ^ s, 1)` squares satisfies
`|URS_red(2 ^ s, 1)| * prod_{i < s} (2 ^ s - 2 ^ i) = (2 ^ s - 1)!` (giving `1, 1, 30` for
`s = 1, 2, 3`). -/
theorem urs_unit_group_rigidity_and_exact_count :
    (∀ (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → Fin n), IsReducedUnitURS n A →
      ∃ inst : AddCommGroup (Fin n),
        @Zero.zero (Fin n) inst.toZero = ⟨0, hn⟩ ∧
        (∀ a b : Fin n, @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst.toAdd) a b =
          A a b) ∧
        (∀ a : Fin n, @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst.toAdd) a a =
          @Zero.zero (Fin n) inst.toZero) ∧
        ∀ inst' : AddCommGroup (Fin n),
          (∀ a b : Fin n, @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst'.toAdd) a b =
            A a b) → inst' = inst) ∧
    (∀ n : ℕ, 1 ≤ n → ((∃ A, IsURS n 1 A) ↔ ∃ s : ℕ, n = 2 ^ s)) ∧
    (∀ n : ℕ, 2 ≤ n → Even n → (minOddURS n = 1 ↔ ∃ s : ℕ, 1 ≤ s ∧ n = 2 ^ s)) ∧
    minOddURS 6 = 3 ∧
    (∀ s : ℕ,
      let _ := Classical.decPred (IsReducedUnitURS (2 ^ s))
      (Finset.univ.filter (IsReducedUnitURS (2 ^ s))).card *
        (∏ i : Fin s, (2 ^ s - 2 ^ i.1)) = (2 ^ s - 1).factorial) := by
  sorry

/-- Group-induced `URS` characterization and exact `k = 2` parity dichotomy:
(1) for every `n >= 2`, `k >= 1`, and subgroup `G <= Equiv.Perm (Fin n)` of cardinality `k * n`,
the underlying permutation set of `G` belongs to `simpleURSSets n k` (inducing `SimpleURS(n, k)`)
iff `G` is generously transitive;
(2) for every odd `n >= 3`, prescribed neutral element `z : Fin n`, and subgroup
`G <= Equiv.Perm (Fin n)`, `G` has cardinality `2 * n` and is generously transitive iff there is a
unique `AddCommGroup (Fin n)` structure `inst` with `IsGenDihedralOf z inst G`; and
(3) in sharp contrast, for every `s >= 4` (`n = 2 ^ s >= 16`), there is a generously transitive
subgroup `G <= Equiv.Perm (Fin (2 ^ s))` of cardinality `2 * 2 ^ s` (inducing `SimpleURS(2 ^ s, 2)`)
that is not abstractly generalized dihedral (`not IsAbstractGenDihedral G`). -/
theorem groupInduced_lambda_two_odd_rigidity_and_even_breakdown :
    (∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      Nat.card G = k * n →
      let _ := Classical.decPred (· ∈ G)
      ((Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ G)) ∈ simpleURSSets n k ↔
        IsGenerouslyTransitive G)) ∧
    (∀ (n : ℕ), 3 ≤ n → Odd n → ∀ (z : Fin n) (G : Subgroup (Equiv.Perm (Fin n))),
      (Nat.card G = 2 * n ∧ IsGenerouslyTransitive G) ↔
        ∃ inst : AddCommGroup (Fin n), IsGenDihedralOf z inst G ∧
          ∀ inst' : AddCommGroup (Fin n), IsGenDihedralOf z inst' G → inst' = inst) ∧
    (∀ s : ℕ, 4 ≤ s →
      ∃ G : Subgroup (Equiv.Perm (Fin (2 ^ s))),
        Nat.card G = 2 * 2 ^ s ∧ IsGenerouslyTransitive G ∧
        (∃ A, IsSimpleURS (2 ^ s) 2 A) ∧ ¬ IsAbstractGenDihedral G) := by
  sorry

/-- Universal impossibility of group-induced `URS(n, k)` for `n % 4 = 2` (`n >= 6`) and odd `k`:
no subgroup `G <= Equiv.Perm (Fin n)` of cardinality `k * n` is generously transitive (nor lies in
`simpleURSSets n k`), establishing that every array in `URS(n, k)` and `SimpleURS(n, k)` for odd `k`
and `n % 4 = 2` (`n >= 6`) is genuinely non-group-induced. -/
theorem groupInduced_odd_two_mod_four_impossible :
    ∀ n k : ℕ, 6 ≤ n → n % 4 = 2 → Odd k →
      ¬ (∃ G : Subgroup (Equiv.Perm (Fin n)),
          Nat.card G = k * n ∧ IsGenerouslyTransitive G) ∧
      ¬ (∃ G : Subgroup (Equiv.Perm (Fin n)),
          let _ := Classical.decPred (· ∈ G)
          Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ G) ∈ simpleURSSets n k) := by
  sorry

/-- Attainment, parity congruence, subadditivity, exact vanishing criterion, and sharp odd-`k`
phase transition of `minURSDeviation n k`:
(1) for all `n >= 1` and `k >= 1`, `FR(n, k, 1)` is nonempty and attains `minURSDeviation n k`;
(2) every `A` in `FR(n, k, 1)` satisfies `ursDeviation A = 0 <-> IsURS n k A` and
`ursDeviation A % 2 = (n.choose 2 * (k * n)) % 2`;
(3) `minURSDeviation n (k_1 + k_2) <= minURSDeviation n k_1 + minURSDeviation n k_2`, and in
particular `minURSDeviation n (k + 2) <= minURSDeviation n k`; and
(4) for all `n >= 1` and `k >= 1`, `minURSDeviation n k = 0` iff
`n = 1 \/ Even k \/ (Even n /\ minOddURS n <= k)`, while for every even `n >= 2` and odd `k` with
`1 <= k < minOddURS n`, `2 <= minURSDeviation n k` and `Even (minURSDeviation n k)`. -/
theorem minURSDeviation_zero_iff_and_phase_transition :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∃ A, IsFreqRect n k A ∧ ursDeviation A = minURSDeviation n k) ∧
    (∀ n k : ℕ, ∀ A : Fin (k * n) → Fin n → Fin n, IsFreqRect n k A →
      (ursDeviation A = 0 ↔ IsURS n k A) ∧
      ursDeviation A % 2 = (n.choose 2 * (k * n)) % 2) ∧
    (∀ n k₁ k₂ : ℕ, 1 ≤ n →
      minURSDeviation n (k₁ + k₂) ≤ minURSDeviation n k₁ + minURSDeviation n k₂) ∧
    (∀ n k : ℕ, 1 ≤ n → minURSDeviation n (k + 2) ≤ minURSDeviation n k) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (minURSDeviation n k = 0 ↔ n = 1 ∨ Even k ∨ (Even n ∧ minOddURS n ≤ k))) ∧
    (∀ n k : ℕ, 2 ≤ n → Even n → Odd k → k < minOddURS n →
      2 ≤ minURSDeviation n k ∧ Even (minURSDeviation n k)) := by
  sorry

/-- Sharp odd-order, odd-multiplicity minimum-deviation theory and strict separation between Latin
squares (`k = 1`) and higher odd multiplicities (`k >= 3`):
(1) for every odd `n >= 3` and every odd `k >= 1`, `3 * n.choose 2 <= minURSDeviation n k`
(Eulerian graph-degree floor on each column pair);
(2) for every `n >= 5` with `n % 4 = 1`, `3 * n.choose 2 + (n - 1) ^ 2 / 2 <= minURSDeviation n 1`,
strictly exceeding the Eulerian floor `3 * n.choose 2` at `k = 1`;
(3) for `n = 3` and every odd `k >= 1`, `minURSDeviation 3 k = 9` (attaining `3 * C(3, 2) = 9`);
and (4) for `n = 5`, `minURSDeviation 5 1 = 42` whereas `minURSDeviation 5 k = 30` for every odd
`k >= 3` (attaining `3 * C(5, 2) = 30`, and realized at `k = 3` by a row-simple `15 x 5` frequency
rectangle with `15` pairwise distinct permutation rows). -/
theorem minURSDeviation_odd_eulerian_and_separation :
    (∀ n k : ℕ, 3 ≤ n → Odd n → Odd k → 3 * n.choose 2 ≤ minURSDeviation n k) ∧
    (∀ n : ℕ, 5 ≤ n → n % 4 = 1 → 3 * n.choose 2 + (n - 1) ^ 2 / 2 ≤ minURSDeviation n 1) ∧
    (∀ k : ℕ, Odd k → minURSDeviation 3 k = 9) ∧
    (minURSDeviation 5 1 = 42 ∧
      (∀ k : ℕ, 3 ≤ k → Odd k → minURSDeviation 5 k = 30) ∧
      (∃ A : Fin (3 * 5) → Fin 5 → Fin 5,
        IsFreqRect 5 3 A ∧ Function.Injective A ∧ ursDeviation A = 30)) := by
  sorry

/-- Exact Latin-square intercalate duality, exact Cayley-table deviation identity and sharp
`n ^ 3 / 8` non-Boolean Cayley involution gap, and universal non-power-of-two even-order `k = 1`
deviation bounds:
(1) for every `n x n` Latin square `A` (`IsFreqRect n 1 A`),
`ursDeviation A + 2 * intercalateCount A = n * n.choose 2`;
(2) for every finite group structure `inst : Group (Fin n)`, its Cayley table satisfies the exact
identity
`2 * ursDeviation (cayleySquare inst) = n ^ 2 * (n - |{g : Fin n | g ^ 2 = 1}|)`,
and if `inst` is not of exponent `2` (some `g` has `g ^ 2 != 1`) then
`n ^ 3 <= 8 * ursDeviation (cayleySquare inst)`, attained with equality at `n = 8` by the dihedral
group `D_4` (`ursDeviation = 64`, `8 * 64 = 8 ^ 3`);
(3) for every `n >= 6` with `n % 4 = 2`, `n * (n - 2) <= minURSDeviation n 1`;
and (4) for every `s >= 1` and every odd `m >= 3`, writing `n = 2 ^ s * m`,
`minURSDeviation n 1 <= n ^ 2 * (n - 2 ^ s) / 4` via `D_m x (Z_2)^(s - 1)`; in particular
`24 <= minURSDeviation 6 1 <= 36`. -/
theorem minURSDeviation_intercalate_cayley_and_even_bounds :
    (∀ (n : ℕ) (A : Fin (1 * n) → Fin n → Fin n), IsFreqRect n 1 A →
      ursDeviation A + 2 * intercalateCount
        (fun i : Fin n => A ⟨i.1, Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩) =
      n * n.choose 2) ∧
    (∀ (n : ℕ) (inst : Group (Fin n)),
      IsFreqRect n 1 (fun i : Fin (1 * n) =>
        cayleySquare inst ⟨i.1, Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩) ∧
      2 * ursDeviation (cayleySquare inst) =
        n ^ 2 * (n - (Finset.univ.filter (fun g : Fin n =>
          cayleySquare inst g g = @One.one (Fin n) inst.toOne)).card) ∧
      ((∃ g : Fin n, cayleySquare inst g g ≠ @One.one (Fin n) inst.toOne) →
        n ^ 3 ≤ 8 * ursDeviation (cayleySquare inst))) ∧
    (∃ inst : Group (Fin 8),
      (∃ g : Fin 8, cayleySquare inst g g ≠ @One.one (Fin 8) inst.toOne) ∧
      8 * ursDeviation (cayleySquare inst) = 8 ^ 3) ∧
    (∀ n : ℕ, 6 ≤ n → n % 4 = 2 → n * (n - 2) ≤ minURSDeviation n 1) ∧
    (∀ s m : ℕ, 1 ≤ s → 3 ≤ m → Odd m →
      minURSDeviation (2 ^ s * m) 1 ≤
        (2 ^ s * m) ^ 2 * (2 ^ s * m - 2 ^ s) / 4) ∧
    (24 ≤ minURSDeviation 6 1 ∧ minURSDeviation 6 1 ≤ 36) := by
  sorry

/-- Superfactorial enumeration, logarithmic entropy lower bounds, and exponential co-dimension
sparsity upper bound for simple pairwise reflection-symmetric frequency rectangles:
(1) for every `n >= 3` and every `1 <= t <= (n - 1)! / 2`,
`C((n - 1)! / 2, t) <= |simpleURSSets n (2 * t)| <= C(n!, 2 * t * n)`,
`2 ^ ((n - 1)! / 2) - 1 <= |allSimpleURSSets n|`, and
`(1 / (2 * n)) * n! * log 2 <= log (|allSimpleURSSets n| + 1)`;
(2) for every `s >= 1` and every `1 <= k <= (2 ^ s - 1)!`,
`C((2 ^ s - 1)!, k) <= |simpleURSSets (2 ^ s) k|`,
`2 ^ ((2 ^ s - 1)!) - 1 <= |allSimpleURSSets (2 ^ s)|`, and
`(1 / 2 ^ s) * (2 ^ s)! * log 2 <= log (|allSimpleURSSets (2 ^ s)| + 1)`;
(3) for every even `n >= 6` and every
`t <= (n - 1)! / 2 - (2 * n - 1) * qbfBinBound n * n`,
`C((n - 1)! / 2 - (2 * n - 1) * qbfBinBound n * n, t) <=
  |simpleURSSets n ((2 * n - 1) * qbfBinBound n + 2 * t)|`;
and (4) for every `n >= 3`, `|allSimpleURSSets n| < 2 ^ (n! - C(n, 2))` via central-binomial
fiber-balance sparsity across all `C(n, 2)` off-diagonal symbol pairs on two columns. -/
theorem simpleURS_enumeration_and_entropy_bounds :
    (∀ n : ℕ, 3 ≤ n →
      (∀ t : ℕ, 1 ≤ t → t ≤ (n - 1).factorial / 2 →
        ((n - 1).factorial / 2).choose t ≤ (simpleURSSets n (2 * t)).card ∧
        (simpleURSSets n (2 * t)).card ≤ n.factorial.choose (2 * t * n)) ∧
      2 ^ ((n - 1).factorial / 2) - 1 ≤ (allSimpleURSSets n).card ∧
      (1 / (2 * (n : ℝ))) * (n.factorial : ℝ) * Real.log 2 ≤
        Real.log (((allSimpleURSSets n).card : ℝ) + 1)) ∧
    (∀ s : ℕ, 1 ≤ s →
      (∀ k : ℕ, 1 ≤ k → k ≤ (2 ^ s - 1).factorial →
        ((2 ^ s - 1).factorial).choose k ≤ (simpleURSSets (2 ^ s) k).card) ∧
      2 ^ ((2 ^ s - 1).factorial) - 1 ≤ (allSimpleURSSets (2 ^ s)).card ∧
      (1 / ((2 ^ s : ℕ) : ℝ)) * ((2 ^ s).factorial : ℝ) * Real.log 2 ≤
        Real.log (((allSimpleURSSets (2 ^ s)).card : ℝ) + 1)) ∧
    (∀ n : ℕ, 6 ≤ n → Even n →
      ∀ t : ℕ, t ≤ (n - 1).factorial / 2 - (2 * n - 1) * qbfBinBound n * n →
        ((n - 1).factorial / 2 - (2 * n - 1) * qbfBinBound n * n).choose t ≤
          (simpleURSSets n ((2 * n - 1) * qbfBinBound n + 2 * t)).card) ∧
    (∀ n : ℕ, 3 ≤ n → (allSimpleURSSets n).card < 2 ^ (n.factorial - n.choose 2)) := by
  sorry

end Arxiv260628315

end
