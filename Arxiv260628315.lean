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

section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
/-! ### Pillar I: Foundations, Quadruple-Balanced 1-Factor Algebra, and Quasipolynomial Bounds -/
private theorem ct {m n : ℕ} (A : Fin m → Fin n → Fin n) (j1 j2 p : Fin n) :
  (univ.filter (fun i : Fin m => A i j1 = p)).card = ∑ q : Fin n, bivariateFreq A j1 j2 p q := by
 simp only[bivariateFreq];rw[←card_biUnion]
 · congr 1
   ext i;simp only[mem_filter,mem_univ,true_and,mem_biUnion]
   exact⟨fun h=>⟨A i j2,h,rfl⟩,fun⟨_,h,_⟩=>h⟩
 · intro Y _ Z _ d9
   refine disjoint_left.mpr fun i l o => ?_
   simp only[mem_filter,mem_univ,true_and]at l o;exact d9 (l.2.symm.trans o.2)
private theorem b9 {n k : ℕ} (hn : 2 ≤ n) (A : Fin (k * n) → Fin n → Fin n)
  (l : ∀ i : Fin (k * n), Bijective (A i))
  (o : ∀ j1 j2 : Fin n, j1 ≠ j2 → ∀ p q : Fin n,
   bivariateFreq A j1 j2 p q = bivariateFreq A j1 j2 q p)
  (j p : Fin n) :
  (univ.filter (fun i : Fin (k * n) => A i j = p)).card = k := by
 have hall:∀j':Fin n,(univ.filter (fun i:Fin (k*n)=>A i j'=p)).card =
    (univ.filter (fun i:Fin (k*n)=>A i j=p)).card:=by
  intro j'
  by_cases h:j'=j
  · rw[h]
  · rw[ct A j' j p,ct A j j' p]
    refine sum_congr rfl fun q _ => ?_
    rw[o j' j h p q];simp only[bivariateFreq]
    congr 1;ext i
    simp only[mem_filter,mem_univ,true_and,and_comm]
 have hsum:∑j':Fin n,(univ.filter (fun i:Fin (k*n)=>A i j'=p)).card=k*n:=by
  have hswap:∑j':Fin n,(univ.filter (fun i:Fin (k*n)=>A i j'=p)).card =
    ∑i:Fin (k*n),(univ.filter (fun j':Fin n=>A i j'=p)).card:=by
   simp only[card_filter];exact sum_comm
  rw[hswap]
  have hone:∀i:Fin (k*n),(univ.filter (fun j':Fin n=>A i j'=p)).card=1:=by
   intro i
   obtain⟨j0,Y⟩:=(l i).2 p
   rw[card_eq_one]
   refine⟨j0,?_⟩
   ext j'
   simp only[mem_filter,mem_univ,true_and,mem_singleton]
   exact⟨fun h=>(l i).1 (h.trans Y.symm),fun h=>h▸Y⟩
  simp only[hone,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
 rw[sum_congr rfl (fun j' _ => hall j'),sum_const,card_univ,
  Fintype.card_fin,smul_eq_mul,mul_comm]at hsum
 exact Nat.eq_of_mul_eq_mul_right (by omega) hsum
private theorem dg {n k : ℕ} (hn : 2 ≤ n) {A : Fin (k * n) → Fin n → Fin n}
  (hA : IsURS n k A) : Even (k * n) := by
 let j1:Fin n:=⟨0,by omega⟩;let j2:Fin n:=⟨1,by omega⟩
 have hne:j1≠j2:=by intro h;have hv:=congrArg Fin.val h;dsimp only[j1,j2]at hv;omega
 let l:=univ.filter (fun i:Fin (k*n)=>A i j1<A i j2)
 let o:=univ.filter (fun i:Fin (k*n)=>A i j2<A i j1)
 have hpart:l.card+o.card=k*n:=by
  rw[←card_union_of_disjoint]
  · have hu:l∪o=univ:=by
      ext i;simp only[l,o,mem_union,mem_filter,mem_univ,true_and,iff_true]
      have hneq:A i j1≠A i j2:=fun h=>hne ((hA.1 i).1 h);exact lt_or_gt_of_ne hneq
    rw[hu,card_univ,Fintype.card_fin]
  · refine disjoint_left.mpr fun i q5 q6 => ?_
    simp only[l,o,mem_filter,mem_univ,true_and]at q5 q6;exact lt_asymm q5 q6
 have q0:l.card=∑pq∈univ.filter (fun x:Fin n×Fin n=>x.1<x.2),bivariateFreq A j1 j2 pq.1 pq.2:=by
  simp only[bivariateFreq];rw[←card_biUnion]
  · congr 1
    ext i;simp only[l,mem_filter,mem_univ,true_and,mem_biUnion,Prod.exists]
    exact⟨fun h=>⟨A i j1,A i j2,h,rfl,rfl⟩,fun⟨_,_,h,Y,Z⟩=>Y▸Z▸h⟩
  · intro x _ y _ d9
    refine disjoint_left.mpr fun i q5 q6 => ?_
    simp only[mem_filter,mem_univ,true_and]at q5 q6
    exact d9 (Prod.ext (q5.1.symm.trans q6.1) (q5.2.symm.trans q6.2))
 have q4:o.card=∑pq∈univ.filter (fun x:Fin n×Fin n=>x.1<x.2),bivariateFreq A j1 j2 pq.2 pq.1:=by
  simp only[bivariateFreq];rw[←card_biUnion]
  · congr 1
    ext i;simp only[o,mem_filter,mem_univ,true_and,mem_biUnion,Prod.exists]
    exact⟨fun h=>⟨A i j2,A i j1,h,rfl,rfl⟩,fun⟨_,_,h,Y,Z⟩=>Y▸Z▸h⟩
  · intro x _ y _ d9
    refine disjoint_left.mpr fun i q5 q6 => ?_
    simp only[mem_filter,mem_univ,true_and]at q5 q6
    exact d9 (Prod.ext (q5.2.symm.trans q6.2) (q5.1.symm.trans q6.1))
 have heq:l.card=o.card:=by rw[q0,q4];exact sum_congr rfl fun pq _ => hA.2.2 j1 j2 hne pq.1 pq.2
 exact⟨l.card,by omega⟩
private def aw {n k₁ k₂ : ℕ} (l : Fin (k₁ * n) → Fin n → Fin n)
  (A2 : Fin (k₂ * n) → Fin n → Fin n) (i : Fin ((k₁ + k₂) * n)) (j : Fin n) : Fin n :=
 if h : i.1 < k₁ * n then l ⟨i.1, h⟩ j
 else A2 ⟨i.1 - k₁ * n, by have : i.1 < k₁ * n + k₂ * n := add_mul k₁ k₂ n ▸ i.2; omega⟩ j
private theorem bO {n k₁ k₂ : ℕ} (l : Fin (k₁ * n) → Fin n → Fin n)
  (A2 : Fin (k₂ * n) → Fin n → Fin n) (j1 j2 p q : Fin n) :
  bivariateFreq (aw l A2) j1 j2 p q = bivariateFreq l j1 j2 p q + bivariateFreq A2 j1 j2 p q := by
 let o:=univ.filter (fun i:Fin ((k₁ + k₂)*n)=>i.1<k₁ * n∧aw l A2 i j1=p∧aw l A2 i j2=q)
 let Y:=univ.filter (fun i:Fin ((k₁ + k₂)*n)=>¬i.1<k₁ * n∧aw l A2 i j1=p∧aw l A2 i j2=q)
 have hu:univ.filter (fun i=>aw l A2 i j1=p∧aw l A2 i j2=q)=o∪Y:=by
  ext i;simp only[o,Y,mem_union,mem_filter,mem_univ,true_and]
  by_cases h:i.1<k₁ * n<;>simp only[h,not_true_eq_false,not_false_eq_true,
   true_and,false_and,or_false,false_or]
 have hd:Disjoint o Y:=disjoint_left.mpr fun i Z q0=>by
  simp only[o,Y,mem_filter,mem_univ,true_and]at Z q0;exact q0.1 Z.1
 simp only[bivariateFreq];rw[hu,card_union_of_disjoint hd];congr 1
 · refine card_bij (fun i hi=>(⟨i.1,(mem_filter.mp hi).2.1⟩:Fin _)) ?_ ?_ ?_
   · intro i hi
     rcases(mem_filter.mp hi).2 with⟨d9,Z,q0⟩
     simp only[aw,d9,↓reduceDIte]at Z q0;exact mem_filter.mpr ⟨mem_univ _,Z,q0⟩
   · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
   · intro i hi
     have d9:i.1<(k₁ + k₂)*n:=by rw[add_mul];have:=i.2;omega
     refine⟨⟨i.1,d9⟩,mem_filter.mpr ⟨mem_univ _,by dsimp only;exact i.2,?_⟩,Fin.ext rfl⟩
     simp only[aw,i.2,↓reduceDIte,Fin.eta]
     exact(mem_filter.mp hi).2
 · refine card_bij (fun i hi=>(⟨i.1-k₁ * n,by
      have:=(mem_filter.mp hi).2.1
      have : i.1<k₁ * n+k₂ * n:=add_mul k₁ k₂ n▸i.2;omega⟩:Fin _)) ?_ ?_ ?_
   · intro i hi
     rcases(mem_filter.mp hi).2 with⟨e6,Z,q0⟩
     simp only[aw,e6,↓reduceDIte]at Z q0;exact mem_filter.mpr ⟨mem_univ _,Z,q0⟩
   · intro a ha b hb h
     have ga:=(mem_filter.mp ha).2.1;have gb:=(mem_filter.mp hb).2.1
     have hv:=Fin.mk.inj h;exact Fin.ext (by omega)
   · intro i hi
     have d9:k₁ * n+i.1<(k₁ + k₂)*n:=by rw[add_mul];have:=i.2;omega
     have e6:¬(k₁ * n+i.1<k₁ * n):=by omega
     refine⟨⟨k₁ * n+i.1,d9⟩,mem_filter.mpr ⟨mem_univ _,e6,?_⟩,Fin.ext (by dsimp only;omega)⟩
     simp only[aw,e6,↓reduceDIte,add_tsub_cancel_left,Fin.eta]
     exact(mem_filter.mp hi).2
private theorem cQ {n k₁ k₂ : ℕ} {l : Fin (k₁ * n) → Fin n → Fin n}
    {A2 : Fin (k₂ * n) → Fin n → Fin n} (o : IsFreqRect n k₁ l) (Y : IsFreqRect n k₂ A2) :
    IsFreqRect n (k₁ + k₂) (aw l A2) := by
  refine⟨fun i => ?_,fun j p => ?_⟩
  · by_cases h:i.1<k₁ * n
    · have heq:aw l A2 i=l ⟨i.1,h⟩:=funext fun j=>dif_pos h
      rw[heq];exact o.1 _
    · have hsub:i.1-k₁ * n<k₂ * n:=by
        have : i.1<k₁ * n+k₂ * n:=add_mul k₁ k₂ n▸i.2;omega
      have heq:aw l A2 i=A2 ⟨i.1-k₁ * n,hsub⟩:=funext fun j=>dif_neg h
      rw[heq];exact Y.1 _
  · have hb:∀{m:ℕ} (B:Fin m→Fin n→Fin n),
        (univ.filter (fun i:Fin m=>B i j=p)).card=bivariateFreq B j j p p:=by
      intro m B;simp only[bivariateFreq,and_self]
    rw[hb,bO,←hb,←hb,o.2 j p,Y.2 j p]
private theorem bU {n k₁ k₂ : ℕ} {l : Fin (k₁ * n) → Fin n → Fin n}
  {A2 : Fin (k₂ * n) → Fin n → Fin n} (o : IsURS n k₁ l) (Y : IsURS n k₂ A2) :
  IsURS n (k₁ + k₂) (aw l A2) := by
 have hfr:=cQ ⟨o.1,o.2.1⟩ ⟨Y.1,Y.2.1⟩
 refine⟨hfr.1,hfr.2,fun j1 j2 Z p q => ?_⟩
 rw[bO,bO,o.2.2 j1 j2 Z p q,Y.2.2 j1 j2 Z p q]
private def aA (l k₁ o k₂ : ℕ) : Fin (k₁ * l) × Fin (k₂ * o) ≃ Fin (k₁ * k₂ * (l * o)) :=
 finProdFinEquiv.trans (finCongr (by ring))
private def aJ {o k₁ Y k₂ : ℕ} (l : Fin (k₁ * o) → Fin o → Fin o)
  (A2 : Fin (k₂ * Y) → Fin Y → Fin Y) :
  Fin (k₁ * k₂ * (o * Y)) → Fin (o * Y) → Fin (o * Y) :=
 fun i j =>
  let r := (aA o k₁ Y k₂).symm i;let c := finProdFinEquiv.symm j
  finProdFinEquiv (l r.1 c.1, A2 r.2 c.2)
private theorem cu {q8 k₁ q9 k₂ : ℕ} (l : Fin (k₁ * q8) → Fin q8 → Fin q8)
  (A2 : Fin (k₂ * q9) → Fin q9 → Fin q9) (j1 j2 p q : Fin (q8 * q9)) :
  bivariateFreq (aJ l A2) j1 j2 p q =
   bivariateFreq l (finProdFinEquiv.symm j1).1 (finProdFinEquiv.symm j2).1
    (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
   bivariateFreq A2 (finProdFinEquiv.symm j1).2 (finProdFinEquiv.symm j2).2
    (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by
 simp only[bivariateFreq,←card_product]
 refine card_bij (fun i _ => (aA q8 k₁ q9 k₂).symm i) ?_ ?_ ?_
 · intro i hi
   rcases(mem_filter.mp hi).2 with⟨q4,q5⟩
   have Z:(l _ _,A2 _ _)=finProdFinEquiv.symm p:=(eq_symm_apply finProdFinEquiv).mpr q4
   have q0:(l _ _,A2 _ _)=finProdFinEquiv.symm q:=(eq_symm_apply finProdFinEquiv).mpr q5
   exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst Z,congrArg Prod.fst q0⟩,
    mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd Z,congrArg Prod.snd q0⟩⟩
 · intro a _ b _ h;exact(aA q8 k₁ q9 k₂).symm.injective h
 · rintro⟨q6,q7⟩ h
   rcases mem_product.mp h with⟨q4,q5⟩
   rcases(mem_filter.mp q4).2 with⟨a₁,a₂⟩
   rcases(mem_filter.mp q5).2 with⟨o,Y⟩
   refine⟨aA q8 k₁ q9 k₂ (q6,q7),mem_filter.mpr ⟨mem_univ _,?_⟩,(aA q8 k₁ q9 k₂).symm_apply_apply _⟩
   simp only[aJ,symm_apply_apply]
   exact⟨(eq_symm_apply finProdFinEquiv).mp (Prod.ext a₁ o),
    (eq_symm_apply finProdFinEquiv).mp (Prod.ext a₂ Y)⟩
private theorem cb {q4 k₁ q5 k₂ : ℕ} {l : Fin (k₁ * q4) → Fin q4 → Fin q4}
  {A2 : Fin (k₂ * q5) → Fin q5 → Fin q5} (Z : IsURS q4 k₁ l) (q0 : IsURS q5 k₂ A2) :
  IsURS (q4 * q5) (k₁ * k₂) (aJ l A2) := by
 have hbiv_diag:∀{m:ℕ} (B:Fin (m*q4)→Fin q4→Fin q4),IsURS q4 m B →
   ∀c x y:Fin q4,bivariateFreq B c c x y=bivariateFreq B c c y x:=by
  intro m B _ c x y
  by_cases hxy:x=y
  · rw[hxy]
  · have h0:∀u v:Fin q4,u≠v→bivariateFreq B c c u v=0:=by
      intro u v d9
      simp only[bivariateFreq,card_eq_zero,Finset.filter_eq_empty_iff,mem_univ,forall_true_left]
      rintro i ⟨hu,hv⟩;exact d9 (hu.symm.trans hv)
    rw[h0 x y hxy,h0 y x (Ne.symm hxy)]
 have hbiv_diag₂ : ∀{m:ℕ} (B:Fin (m*q5)→Fin q5→Fin q5),IsURS q5 m B →
   ∀c x y:Fin q5,bivariateFreq B c c x y=bivariateFreq B c c y x:=by
  intro m B _ c x y
  by_cases hxy:x=y
  · rw[hxy]
  · have h0:∀u v:Fin q5,u≠v→bivariateFreq B c c u v=0:=by
      intro u v d9
      simp only[bivariateFreq,card_eq_zero,Finset.filter_eq_empty_iff,mem_univ,forall_true_left]
      rintro i ⟨hu,hv⟩;exact d9 (hu.symm.trans hv)
    rw[h0 x y hxy,h0 y x (Ne.symm hxy)]
 refine⟨fun i => ?_,fun j p => ?_,fun j1 j2 _ p q => ?_⟩
 · let r:=(aA q4 k₁ q5 k₂).symm i
   exact finProdFinEquiv.bijective.comp
    ((Bijective.prodMap (Z.1 r.1) (q0.1 r.2)).comp finProdFinEquiv.symm.bijective)
 · have heq:(univ.filter (fun i=>aJ l A2 i j=p)).card=bivariateFreq (aJ l A2) j j p p:=by
     simp only[bivariateFreq,and_self]
   rw[heq,cu];simp only[bivariateFreq,and_self,Z.2.1,q0.2.1]
 · rw[cu,cu]
   congr 1
   · by_cases o:(finProdFinEquiv.symm j1).1=(finProdFinEquiv.symm j2).1
     · rw[o];exact hbiv_diag l Z _ _ _
     · exact Z.2.2 _ _ o _ _
   · by_cases Y:(finProdFinEquiv.symm j1).2=(finProdFinEquiv.symm j2).2
     · rw[Y];exact hbiv_diag₂ A2 q0 _ _ _
     · exact q0.2.2 _ _ Y _ _
private theorem bV {q8 k₁ q9 k₂ : ℕ} (Z : 1 ≤ q8) (q0 : 1 ≤ q9)
  {l : Fin (k₁ * q8) → Fin q8 → Fin q8} {A2 : Fin (k₂ * q9) → Fin q9 → Fin q9}
  (q6 : IsSimpleURS q8 k₁ l) (q7 : IsSimpleURS q9 k₂ A2) :
  IsSimpleURS (q8 * q9) (k₁ * k₂) (aJ l A2) := by
 refine⟨cb q6.1 q7.1,fun i i' d9 => ?_⟩
 let qa:Fin q8:=⟨0,by omega⟩;let qb:Fin q9:=⟨0,by omega⟩
 have q4:l ((aA q8 k₁ q9 k₂).symm i).1=l ((aA q8 k₁ q9 k₂).symm i').1:=by
  funext o
  have h:=congrFun d9 (finProdFinEquiv (o,qb));dsimp only[aJ]at h
  rw[finProdFinEquiv.symm_apply_apply]at h
  exact(Prod.mk.inj (finProdFinEquiv.injective h)).1
 have q5:A2 ((aA q8 k₁ q9 k₂).symm i).2=A2 ((aA q8 k₁ q9 k₂).symm i').2:=by
  funext Y
  have h:=congrFun d9 (finProdFinEquiv (qa,Y));dsimp only[aJ]at h
  rw[finProdFinEquiv.symm_apply_apply]at h
  exact(Prod.mk.inj (finProdFinEquiv.injective h)).2
 exact(aA q8 k₁ q9 k₂).symm.injective (Prod.ext (q6.2 q4) (q7.2 q5))
private def aO (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) (j : Fin n) : Fin n :=
 match n, hn with
 | m + 1, _ =>
  let a : ZMod (m + 1) := if i.1 < m + 1 then (i.1 : ZMod (m + 1))
   else ((i.1 - (m + 1) : ℕ) : ZMod (m + 1))
  let x : ZMod (m + 1) := (j.1 : ZMod (m + 1))
  let y : ZMod (m + 1) := if i.1 < m + 1 then a + x else a - x
  ⟨y.val, y.val_lt⟩
private theorem cJ {n : ℕ} (hn : 1 ≤ n) : IsURS n 2 (aO n hn) := by
 rcases n with _|m
 · omega
 let toZ:Fin (m+1)≃ZMod (m+1) :=
  { toFun:=fun x=>(x.1:ZMod (m+1))
    invFun:=fun z=>⟨z.val,z.val_lt⟩
    left_inv:=fun x=>Fin.ext (ZMod.val_natCast_of_lt x.2)
    right_inv:=fun z=>natCast_zmod_val z }
 let rowE:Bool×ZMod (m+1)≃Fin (2*(m+1)) :=
  { toFun:=fun ba=>if ba.1 then⟨ba.2.val,by have:=ba.2.val_lt;omega⟩
      else⟨(m+1)+ba.2.val,by have:=ba.2.val_lt;omega⟩
    invFun:=fun i=>if i.1<m+1 then(true,(i.1:ZMod (m+1)))
      else(false,((i.1-(m+1):ℕ):ZMod (m+1)))
    left_inv:=fun⟨b,a⟩=>by
      cases b
      · have hge:¬((m+1)+a.val<m+1):=by omega
        simp only[Bool.false_eq_true,↓reduceIte,hge,add_tsub_cancel_left,natCast_zmod_val]
      · simp only[↓reduceIte,a.val_lt,natCast_zmod_val]
    right_inv:=fun i=>by
      by_cases hi:i.1<m+1
      · simp only[hi,↓reduceIte];exact Fin.ext (ZMod.val_natCast_of_lt hi)
      · have hsub:i.1-(m+1)<m+1:=by have:=i.2;omega
        simp only[hi,Bool.false_eq_true,↓reduceIte]
        exact Fin.ext (by dsimp only;rw[ZMod.val_natCast_of_lt hsub];omega) }
 have hval:∀(b:Bool) (a:ZMod (m+1)) (j:Fin (m+1)),aO (m+1) hn (rowE (b,a)) j =
    toZ.symm (if b then a+toZ j else a-toZ j):=by
  intro b a j;have he:=rowE.left_inv (b,a)
  cases b
  · have hge:¬((m+1)+a.val<m+1):=by omega
    simp only[aO,rowE,toZ,coe_fn_mk,coe_fn_symm_mk,
     Bool.false_eq_true,↓reduceIte,hge,add_tsub_cancel_left,natCast_zmod_val]
  · simp only[aO,rowE,toZ,coe_fn_mk,coe_fn_symm_mk,↓reduceIte,a.val_lt,natCast_zmod_val]
 refine⟨fun i => ?_,fun j p => ?_,fun j1 j2 _ p q => ?_⟩
 · obtain⟨⟨b,a⟩,rfl⟩:=rowE.surjective i
   have hf:aO (m+1) hn (rowE (b,a)) =
    fun j=>toZ.symm (if b then a+toZ j else a-toZ j):=funext (hval b a)
   rw[hf]
   refine toZ.symm.bijective.comp ((?_ : Bijective
    (fun z:ZMod (m+1)=>if b then a+z else a-z)).comp toZ.bijective)
   cases b
   · exact⟨fun x y h=>by simpa only[Bool.false_eq_true,↓reduceIte,sub_right_inj] using h,
      fun y=>⟨a-y,by simp only[Bool.false_eq_true,↓reduceIte,sub_sub_cancel]⟩⟩
   · exact⟨fun x y h=>by simpa only[↓reduceIte,add_right_inj] using h,
      fun y=>⟨y-a,by simp only[↓reduceIte,add_sub_cancel]⟩⟩
 · let q7:=rowE (true,toZ p-toZ j)
   let q8:=rowE (false,toZ p+toZ j)
   have hne:q7≠q8:=fun h=>by have:=rowE.injective h;cases congrArg Prod.fst this
   have hset:univ.filter (fun i=>aO (m+1) hn i j=p)={q7,q8}:=by
    ext i
    obtain⟨⟨b,a⟩,rfl⟩:=rowE.surjective i
    simp only[mem_filter,mem_univ,true_and,mem_insert,
     mem_singleton,hval,q7,q8,rowE.apply_eq_iff_eq,Prod.mk.injEq,symm_apply_eq]
    cases b
    · simp only[Bool.false_eq_true,↓reduceIte,false_and,true_and,false_or,sub_eq_iff_eq_add]
    · simp only[↓reduceIte,Bool.true_eq_false,true_and,false_and,or_false,eq_sub_iff_add_eq]
   rw[hset,Finset.card_pair hne]
 · simp only[bivariateFreq]
   refine card_bij (fun i _ =>
    let ba:=rowE.symm i
    rowE (!ba.1,if ba.1 then toZ j1+toZ q else toZ q-toZ j1)) ?_ ?_ ?_
   · intro i hi
     obtain⟨⟨b,a⟩,rfl⟩:=rowE.surjective i
     rcases(mem_filter.mp hi).2 with⟨q5,q6⟩
     rw[hval,symm_apply_eq]at q5 q6
     simp only[mem_filter,mem_univ,true_and,symm_apply_apply,hval,symm_apply_eq]
     cases b
     · simp only[Bool.false_eq_true,Bool.not_false,↓reduceIte]at q5 q6 ⊢
       exact⟨sub_add_cancel _ _,by rw[←q5,←q6];ring⟩
     · simp only[Bool.not_true,Bool.false_eq_true,↓reduceIte]at q5 q6 ⊢
       exact⟨add_sub_cancel_left _ _,by rw[←q5,←q6];ring⟩
   · intro q7 q0 q8 q4 h
     obtain⟨⟨l,a₁⟩,rfl⟩:=rowE.surjective q7
     obtain⟨⟨o,a₂⟩,rfl⟩:=rowE.surjective q8
     simp only[symm_apply_apply,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]at h
     have hb:l=o:=Bool.not_inj h.1;subst hb
     have Y:=(mem_filter.mp q0).2.1;have Z:=(mem_filter.mp q4).2.1;rw[hval,symm_apply_eq]at Y Z
     congr 1;congr 1
     cases l
     · simp only[Bool.false_eq_true,↓reduceIte]at Y Z
       calc a₁ = a₁ - toZ j1+toZ j1:=(sub_add_cancel _ _).symm
         _ = a₂ - toZ j1+toZ j1:=by rw[Y,Z]
         _ = a₂ := sub_add_cancel _ _
     · simp only[↓reduceIte]at Y Z;exact add_right_cancel (Y.trans Z.symm)
   · intro i hi
     obtain⟨⟨b,a⟩,rfl⟩:=rowE.surjective i
     rcases(mem_filter.mp hi).2 with⟨q5,q6⟩
     rw[hval,symm_apply_eq]at q5 q6
     refine⟨rowE (!b,if b then toZ j1+toZ p else toZ p-toZ j1),?_,?_⟩
     · simp only[mem_filter,mem_univ,true_and,hval,symm_apply_eq]
       cases b
       · simp only[Bool.false_eq_true,Bool.not_false,↓reduceIte]at q5 q6 ⊢
         exact⟨sub_add_cancel _ _,by rw[←q5,←q6];ring⟩
       · simp only[Bool.not_true,Bool.false_eq_true,↓reduceIte]at q5 q6 ⊢
         exact⟨add_sub_cancel_left _ _,by rw[←q5,←q6];ring⟩
     · simp only[symm_apply_apply,Bool.not_not,rowE.apply_eq_iff_eq,Prod.mk.injEq,true_and]
       cases b
       · simp only[Bool.false_eq_true,Bool.not_false,↓reduceIte]at q5 ⊢;rw[←q5];ring
       · simp only[Bool.not_true,Bool.false_eq_true,↓reduceIte]at q5 ⊢;rw[←q5];ring
private theorem cZ {n k : ℕ} (hn : 1 ≤ n) (he : Even k) :
  ∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A := by
 obtain⟨t,rfl⟩:=he
 induction t with
 | zero =>
  refine⟨fun i=>Fin.elim0 (by simp only[Nat.add_zero,Nat.zero_mul]at i;exact i),
    fun i=>Fin.elim0 (by simp only[Nat.add_zero,Nat.zero_mul]at i;exact i),
    fun _ _ => ?_,fun _ _ _ _ _ => ?_⟩
  · simp only[Nat.add_zero,card_eq_zero,Finset.filter_eq_empty_iff,mem_univ,forall_true_left]
    intro i;exact Fin.elim0 (by simp only[Nat.zero_mul]at i;exact i)
  · simp only[bivariateFreq]
    congr 1;ext i;exact Fin.elim0 (by simp only[Nat.add_zero,Nat.zero_mul]at i;exact i)
 | succ t ih =>
  obtain⟨A0,l⟩:=ih
  have hk:t+1+(t+1)=(t+t)+2:=by omega
  rw[hk]
  exact⟨aw A0 (aO n hn),bU l (cJ hn)⟩
private theorem dr {n k : ℕ} {A : Fin (k * n) → Fin n → Fin n} (hA : IsURS n k A) :
    IsStrengthTwoPSCA A ∧ ∃ A' : Fin (k * n) → Fin n → Fin n, IsURS n k A' ∧
        ∀ i : Fin (k * n), ∀ j : Fin n, A i (A' i j) = j := by
  constructor
  · refine⟨hA.1,fun p q _ => ?_⟩
    have hcnt:∀u v:Fin n,(univ.filter (fun i:Fin (k*n) =>
          ∃j1 j2:Fin n,j1<j2∧A i j1=u∧A i j2=v)).card =
        ∑jj∈univ.filter (fun x:Fin n×Fin n=>x.1<x.2),bivariateFreq A jj.1 jj.2 u v:=by
      intro u v;simp only[bivariateFreq];rw[←card_biUnion]
      · congr 1
        ext i;simp only[mem_filter,mem_univ,true_and,mem_biUnion,Prod.exists]
      · intro x _ y _ Z
        refine disjoint_left.mpr fun i l o => ?_
        simp only[mem_filter,mem_univ,true_and]at l o
        exact Z (Prod.ext ((hA.1 i).1 (l.1.trans o.1.symm)) ((hA.1 i).1 (l.2.trans o.2.symm)))
    rw[hcnt p q,hcnt q p]
    exact sum_congr rfl fun jj Y=>by
      simp only[mem_filter,mem_univ,true_and]at Y;exact hA.2.2 jj.1 jj.2 (ne_of_lt Y) p q
  · let e:Fin (k*n)→Perm (Fin n):=fun i=>ofBijective (A i) (hA.1 i)
    refine⟨fun i j=>(e i).symm j,⟨fun i=>(e i).symm.bijective,fun j p => ?_,
      fun j1 j2 _ p q => ?_⟩,fun i j=>(e i).apply_symm_apply j⟩
    · have hiff:∀i:Fin (k*n),(e i).symm j=p↔A i p=j:=fun i=>(symm_apply_eq (e i)).trans eq_comm
      simp only[hiff];exact hA.2.1 p j
    · have hiff:∀(i:Fin (k*n)) (u v x y:Fin n),
          ((e i).symm u=x∧(e i).symm v=y)↔(A i x=u∧A i y=v):=fun i u v x y =>
        and_congr ((symm_apply_eq (e i)).trans eq_comm)
          ((symm_apply_eq (e i)).trans eq_comm)
      by_cases hpq:p=q
      · subst hpq;simp only[bivariateFreq,hiff]
      · simp only[bivariateFreq,hiff]
        have h:=hA.2.2 p q hpq j1 j2;simp only[bivariateFreq]at h
        exact h.trans (by congr 1;ext i;simp only[mem_filter,mem_univ,true_and,and_comm])
end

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
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n k hn A
    exact⟨fun h=>⟨h.1,h.2.2⟩,fun⟨hb,hs⟩=>⟨hb,b9 hn A hb hs,hs⟩⟩
  · rintro n k hn ⟨A,hA⟩;exact dg hn hA
  · rintro n k hn hon hok ⟨A,hA⟩
    exact(Nat.not_even_iff_odd.mpr (hok.mul hon)) (dg (by omega) hA)
  · rintro n k₁ k₂ ⟨A₁,h₁⟩ ⟨A₂,h₂⟩
    exact⟨aw A₁ A₂,bU h₁ h₂⟩
  · rintro n₁ k₁ n₂ k₂ ⟨A₁,h₁⟩ ⟨A₂,h₂⟩
    exact⟨aJ A₁ A₂,cb h₁ h₂⟩
  · rintro n₁ k₁ n₂ k₂ hn₁ hn₂ ⟨A₁,h₁⟩ ⟨A₂,h₂⟩
    exact⟨aJ A₁ A₂,bV hn₁ hn₂ h₁ h₂⟩
  · intro n k A hA;exact dr hA
  · intro n k hn he;exact cZ hn he
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private def ac {n r : ℕ} (M : Fin (r * (n - 1)) → Perm (Fin n))
  (i : Fin (r * n)) (j : Fin n) : Fin n :=
 if h : i.1 < r then j
 else M ⟨i.1 - r, by
  have hi := i.2
  cases n with
  | zero => simp only [Nat.mul_zero] at hi; omega
  | succ m =>
   have he : r * (m + 1) = r + r * m := by ring
   simp only[Nat.add_sub_cancel];omega⟩ j
private theorem bS {n r : ℕ} (hn : 1 ≤ n) (M : Fin (r * (n - 1)) → Perm (Fin n))
  (j1 j2 p q : Fin n) :
  bivariateFreq (ac M) j1 j2 p q = (if j1 = p ∧ j2 = q then r else 0) +
   (univ.filter (fun t : Fin (r * (n - 1)) => M t j1 = p ∧ M t j2 = q)).card := by
 have hsplit:r+r*(n-1)=r*n:=by
  cases n with
  | zero=>omega|succ m=>simp only[Nat.add_sub_cancel];ring
 let l:=univ.filter (fun i:Fin (r*n)=>i.1<r∧ac M i j1=p∧ac M i j2=q)
 let o:=univ.filter (fun i:Fin (r*n)=>¬i.1<r∧ac M i j1=p∧ac M i j2=q)
 have hu:univ.filter (fun i=>ac M i j1=p∧ac M i j2=q)=l∪o:=by
  ext i;simp only[l,o,mem_union,mem_filter,mem_univ,true_and]
  by_cases h:i.1<r<;>simp only[h,not_true_eq_false,not_false_eq_true,
   true_and,false_and,or_false,false_or]
 have hd:Disjoint l o:=disjoint_left.mpr fun i Y Z=>(mem_filter.mp Z).2.1 (mem_filter.mp Y).2.1
 simp only[bivariateFreq];rw[hu,card_union_of_disjoint hd];congr 1
 · have hc:l.card=(univ.filter (fun _ : Fin r=>j1=p∧j2=q)).card:=by
     refine card_bij (fun i hi=>(⟨i.1,(mem_filter.mp hi).2.1⟩:Fin _)) ?_ ?_ ?_
     · intro i hi
       rcases(mem_filter.mp hi).2 with⟨d9,Y,Z⟩
       simp only[ac,d9,↓reduceDIte]at Y Z;exact mem_filter.mpr ⟨mem_univ _,Y,Z⟩
     · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
     · intro a ha
       have d9:a.1<r*n:=by have:=a.2;omega
       refine⟨⟨a.1,d9⟩,mem_filter.mpr ⟨mem_univ _,by dsimp only;exact a.2,?_⟩,Fin.ext rfl⟩
       simp only[ac,a.2,↓reduceDIte]
       exact(mem_filter.mp ha).2
   rw[hc]
   split_ifs with h
   · rw[filter_true_of_mem (fun _ _ => h),card_univ,Fintype.card_fin]
   · rw[card_eq_zero,Finset.filter_eq_empty_iff];intro _ _;exact h
 · refine card_bij (fun i hi=>⟨i.1-r,by have:=(mem_filter.mp hi).2.1;have:=i.2;omega⟩) ?_ ?_ ?_
   · intro i hi
     rcases(mem_filter.mp hi).2 with⟨e6,Y,Z⟩
     simp only[ac,e6,↓reduceDIte]at Y Z;exact mem_filter.mpr ⟨mem_univ _,Y,Z⟩
   · intro a ha b hb h
     have:=(mem_filter.mp ha).2.1;have:=(mem_filter.mp hb).2.1
     have hv:=Fin.mk.inj h;exact Fin.ext (by omega)
   · intro b hb
     have d9:r+b.1<r*n:=by have:=b.2;omega
     have e6:¬(r+b.1<r):=by omega
     refine⟨⟨r+b.1,d9⟩,mem_filter.mpr ⟨mem_univ _,e6,?_⟩,Fin.ext (by dsimp only;omega)⟩
     simp only[ac,e6,↓reduceDIte,add_tsub_cancel_left,Fin.eta]
     exact(mem_filter.mp hb).2
private theorem aL {n r : ℕ} (hn : 2 ≤ n) (M : Fin (r * (n - 1)) → Perm (Fin n))
  (Y : ∀ i : Fin (r * (n - 1)), ∀ x : Fin n, M i x ≠ x ∧ M i (M i x) = x) :
  IsQBF n r M ↔ IsURS n r (ac M) := by
 have hn1:1≤n:=by omega
 have hzero_fix:∀j1 j2 p q:Fin n,(j1=p∨j2=q) →
   (univ.filter (fun t:Fin (r*(n-1))=>M t j1=p∧M t j2=q)).card=0:=by
  intro j1 j2 p q h;rw[card_eq_zero,Finset.filter_eq_empty_iff];rintro t _ ⟨l,o⟩
  exact h.elim (fun e=>(Y t j1).1 (l.trans e.symm)) (fun e=>(Y t j2).1 (o.trans e.symm))
 have hzero_cross:∀j1 j2 p q:Fin n,j1≠j2→(j1=q∧j2≠p∨j2=p∧j1≠q) →
   (univ.filter (fun t:Fin (r*(n-1))=>M t j1=p∧M t j2=q)).card=0:=by
  intro j1 j2 p q _ h;rw[card_eq_zero,Finset.filter_eq_empty_iff];rintro t _ ⟨l,o⟩
  rcases h with⟨rfl,Z⟩|⟨rfl,Z⟩
  · exact Z ((Y t j2).2.symm.trans (by rw[o,l]))
  · exact Z ((Y t j1).2.symm.trans (by rw[l,o]))
 constructor
 · rintro⟨_,hedge,hquad⟩
   have hbij:∀i:Fin (r*n),Bijective (ac M i):=by
    intro i
    by_cases hlt:i.1<r
    · have he:ac M i=id:=funext fun j=>dif_pos hlt
      rw[he];exact Function.bijective_id
    · have hsub:i.1-r<r*(n-1):=by
        have hi:=i.2
        have : r+r*(n-1)=r*n:=by
         cases n with|zero=>omega|succ m=>simp only[Nat.add_sub_cancel];ring
        omega
      have he:ac M i=M ⟨i.1-r,hsub⟩:=funext fun j=>dif_neg hlt
      rw[he];exact(M _).bijective
   have hsym:∀j1 j2:Fin n,j1≠j2→∀p q:Fin n,
     bivariateFreq (ac M) j1 j2 p q=bivariateFreq (ac M) j1 j2 q p:=by
    intro j1 j2 Z p q;rw[bS hn1,bS hn1]
    by_cases hpq:p=q
    · subst hpq;rfl
    · by_cases h1:j1=p∧j2=q
      · rcases h1 with⟨rfl,rfl⟩
        have h2:¬(j1=j2∧j2=j1):=fun h=>Z h.1
        simp only[and_self,↓reduceIte,h2,zero_add];rw[hzero_fix _ _ _ _ (Or.inl rfl),add_zero]
        have hfeq:(univ.filter (fun t:Fin (r*(n-1))=>M t j1=j2∧M t j2=j1)) =
          univ.filter (fun t:Fin (r*(n-1))=>M t j1=j2):=by
         ext t;simp only[mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
         intro ht;rw[←ht];exact(Y t j1).2
        rw[hfeq,hedge j1 j2 Z]
      · by_cases h2:j1=q∧j2=p
        · rcases h2 with⟨rfl,rfl⟩
          simp only[h1,↓reduceIte,zero_add,and_self];rw[hzero_fix _ _ _ _ (Or.inl rfl),add_zero]
          have hfeq:(univ.filter (fun t:Fin (r*(n-1))=>M t j1=j2∧M t j2=j1)) =
            univ.filter (fun t:Fin (r*(n-1))=>M t j1=j2):=by
           ext t;simp only[mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
           intro ht;rw[←ht];exact(Y t j1).2
          rw[hfeq,hedge j1 j2 Z]
        · simp only[h1,h2,↓reduceIte,zero_add]
          by_cases hj1p:j1=p
          · subst hj1p
            have hj2q:j2≠q:=fun e=>h1 ⟨rfl,e⟩
            rw[hzero_fix _ _ _ _ (Or.inl rfl),hzero_cross _ _ _ _ Z (Or.inl ⟨rfl,hj2q⟩)]
          · by_cases hj2q:j2=q
            · subst hj2q
              rw[hzero_fix _ _ _ _ (Or.inr rfl),hzero_cross _ _ _ _ Z (Or.inr ⟨rfl,hj1p⟩)]
            · by_cases hj1q:j1=q
              · subst hj1q
                have hj2p:j2≠p:=fun e=>h2 ⟨rfl,e⟩
                rw[hzero_cross _ _ _ _ Z (Or.inl ⟨rfl,hj2p⟩),hzero_fix _ _ _ _ (Or.inl rfl)]
              · by_cases hj2p:j2=p
                · subst hj2p
                  rw[hzero_cross _ _ _ _ Z (Or.inr ⟨rfl,hj1q⟩),hzero_fix _ _ _ _ (Or.inr rfl)]
                · have hq:=hquad j1 p q j2 hj1p hj1q Z hpq (Ne.symm hj2p) (Ne.symm hj2q)
                  refine(?_ : _ = _).trans (hq.trans ?_)
                  · congr 1;ext t
                    simp only[mem_filter,mem_univ,true_and]
                    exact⟨fun⟨a,b⟩=>⟨a,by rw[←b];exact(Y t j2).2⟩,
                     fun⟨a,b⟩=>⟨a,by rw[←b];exact(Y t q).2⟩⟩
                  · congr 1;ext t
                    simp only[mem_filter,mem_univ,true_and]
                    exact⟨fun⟨a,b⟩=>⟨a,by rw[←b];exact(Y t p).2⟩,
                     fun⟨a,b⟩=>⟨a,by rw[←b];exact(Y t j2).2⟩⟩
   exact⟨hbij,b9 hn _ hbij hsym,hsym⟩
 · intro hU
   refine⟨Y,fun a b d9 => ?_,fun a b c d d9 e7 e6 ee e9 e8 => ?_⟩
   · have hs:=hU.2.2 a b d9 a b
     rw[bS hn1,bS hn1]at hs;have h2:¬(a=b∧b=a):=fun h=>d9 h.1
     simp only[and_self,↓reduceIte,h2,zero_add]at hs
     rw[hzero_fix _ _ _ _ (Or.inl rfl),add_zero]at hs
     have hfeq:(univ.filter (fun t:Fin (r*(n-1))=>M t a=b∧M t b=a)) =
       univ.filter (fun t:Fin (r*(n-1))=>M t a=b):=by
      ext t;simp only[mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
      intro ht;rw[←ht];exact(Y t a).2
     rw[hfeq]at hs;exact hs.symm
   · have hs:=hU.2.2 a d e6 b c
     rw[bS hn1,bS hn1]at hs;have h1:¬(a=b∧d=c):=fun h=>d9 h.1
     have h2:¬(a=c∧d=b):=fun h=>e7 h.1
     simp only[h1,h2,↓reduceIte,zero_add]at hs
     convert hs using 2
     · ext t
       simp only[mem_filter,mem_univ,true_and]
       exact⟨fun⟨u,v⟩=>⟨u,by rw[←v];exact(Y t c).2⟩,fun⟨u,v⟩=>⟨u,by rw[←v];exact(Y t d).2⟩⟩
     · ext t
       simp only[mem_filter,mem_univ,true_and]
       exact⟨fun⟨u,v⟩=>⟨u,by rw[←v];exact(Y t b).2⟩,fun⟨u,v⟩=>⟨u,by rw[←v];exact(Y t d).2⟩⟩
private theorem bA : ∃ M : Fin (1 * (2 - 1)) → Perm (Fin 2), IsQBF 2 1 M ∧ Injective M := by
 let sw:Perm (Fin 2) :=
  { toFun:=fun x=>⟨1-x.1,by omega⟩
    invFun:=fun x=>⟨1-x.1,by omega⟩
    left_inv:=fun x=>Fin.ext (by dsimp only;omega)
    right_inv:=fun x=>Fin.ext (by dsimp only;omega) }
 refine⟨fun _ => sw,⟨?_,?_,?_⟩,fun i j _ => Fin.ext (by omega)⟩
 · intro _ x
   refine⟨fun h => ?_,Fin.ext (by simp only[sw,coe_fn_mk];omega)⟩
   have hv:=congrArg Fin.val h;simp only[sw,coe_fn_mk]at hv;omega
 · intro a b l
   have hs:sw a=b:=Fin.ext (by
    have:=Fin.val_ne_of_ne l;simp only[sw,coe_fn_mk];omega)
   rw[filter_true_of_mem (fun _ _ => hs),card_univ,Fintype.card_fin]
 · intro a b c _ l Y _ o _ _
   have:=Fin.val_ne_of_ne l;have:=Fin.val_ne_of_ne Y;have:=Fin.val_ne_of_ne o
   omega
private theorem bB {q8 qa q9 qb : ℕ} (q0 : 2 ≤ q8) (q4 : 2 ≤ q9)
  {M1 : Fin (qa * (q8 - 1)) → Perm (Fin q8)} (q5 : IsQBF q8 qa M1)
  {M2 : Fin (qb * (q9 - 1)) → Perm (Fin q9)} (q6 : IsQBF q9 qb M2) :
  ∃ M : Fin (qa * qb * (q8 * q9 - 1)) → Perm (Fin (q8 * q9)),IsQBF (q8 * q9) (qa * qb) M := by
 let qc:=qa*(q8-1);let qd:=qb*(q9-1)
 have hcard:qa*qd+(qc*qb+qc*qd)=qa*qb*(q8*q9-1):=by
  dsimp only[qc,qd]
  have l:qa+qa*(q8-1)=qa*q8:=by
   cases q8 with|zero=>omega|succ a=>simp only[Nat.add_sub_cancel];ring
  have o:qb+qb*(q9-1)=qb*q9:=by
   cases q9 with|zero=>omega|succ b=>simp only[Nat.add_sub_cancel];ring
  have Y:qa*qb+qa*qb*(q8*q9-1)=qa*qb*(q8*q9):=by
   have hmn1:0<q8*q9:=Nat.mul_pos (by omega) (by omega)
   obtain⟨c,hc⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmn1)
   rw[hc];change qa*qb+qa*qb*c=qa*qb*(c+1);ring
  have ep:(qa+qa*(q8-1))*(qb+qb*(q9-1))=(qa*q8)*(qb*q9):=by rw[l,o]
  have er:(qa*q8)*(qb*q9)=qa*qb*(q8*q9):=by ring
  have el:(qa+qa*(q8-1))*(qb+qb*(q9-1))=qa*qb+(qa*(qb*(q9-1)) +
   (qa*(q8-1)*qb+qa*(q8-1)*(qb*(q9-1)))):=by ring
  omega
 let idxEquiv:(Fin qa×Fin qd)⊕((Fin qc×Fin qb)⊕(Fin qc×Fin qd)) ≃
   Fin (qa*qb*(q8*q9-1)) :=
  ((sumCongr finProdFinEquiv
   ((sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr hcard)
 let mkPerm:Perm (Fin q8)→Perm (Fin q9)→Perm (Fin (q8*q9)) :=
  fun p q=>finProdFinEquiv.symm.trans ((prodCongr p q).trans finProdFinEquiv)
 let M:Fin (qa*qb*(q8*q9-1))→Perm (Fin (q8*q9)):=fun t =>
  match idxEquiv.symm t with
  | inl (_,j)=>mkPerm (Equiv.refl _) (M2 j)|inr (inl (i,_))=>mkPerm (M1 i) (Equiv.refl _)
  | inr (inr (i,j))=>mkPerm (M1 i) (M2 j)
 have hmk_fpf:∀(p:Perm (Fin q8)) (q:Perm (Fin q9)),((∀x,p x≠x)∨(∀y,q y≠y)) →
   (∀x,p (p x)=x)→(∀y,q (q y)=y) →
   ∀z:Fin (q8*q9),mkPerm p q z≠z∧mkPerm p q (mkPerm p q z)=z:=by
  intro p q d9 hp hq z
  obtain⟨⟨x,y⟩,rfl⟩:=finProdFinEquiv.surjective z
  refine⟨fun h => ?_,?_⟩
  · simp only[mkPerm,trans_apply,symm_apply_apply,Equiv.prodCongr_apply,
      Prod.map_apply,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]at h
    exact d9.elim (fun f=>f x h.1) (fun f=>f y h.2)
  · simp only[mkPerm,trans_apply,symm_apply_apply,Equiv.prodCongr_apply,Prod.map_apply,hp x,hq y]
 have hfpf:∀t,∀x:Fin (q8*q9),M t x≠x∧M t (M t x)=x:=by
  intro t x;dsimp only[M]
  rcases idxEquiv.symm t with⟨_,j⟩|⟨i,_⟩|⟨i,j⟩
  · exact hmk_fpf _ _ (Or.inr fun y=>(q6.1 j y).1) (fun _ => rfl) (fun y=>(q6.1 j y).2) x
  · exact hmk_fpf _ _ (Or.inl fun y=>(q5.1 i y).1) (fun y=>(q5.1 i y).2) (fun _ => rfl) x
  · exact hmk_fpf _ _ (Or.inl fun y=>(q5.1 i y).1) (fun y=>(q5.1 i y).2)
     (fun y=>(q6.1 j y).2) x
 have hmn:2≤q8*q9:=by
  calc 2≤2*2:=by omega
    _ ≤ q8*q9:=Nat.mul_le_mul q0 q4
 refine⟨M,(aL hmn M hfpf).mpr ?_⟩
 have hE:=(aL q0 M1 q5.1).mp q5;have hD:=(aL q4 M2 q6.1).mp q6;have hP:=cb hE hD
 have Z:qa+qc=qa*q8:=by
  dsimp only[qc];cases q8 with|zero=>omega|succ a=>simp only[Nat.add_sub_cancel];ring
 have h7:qb+qd=qb*q9:=by
  dsimp only[qd];cases q9 with|zero=>omega|succ b=>simp only[Nat.add_sub_cancel];ring
 have h9:qa*qb+qa*qb*(q8*q9-1)=qa*qb*(q8*q9):=by
  obtain⟨c,hc⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by omega:0<q8*q9))
  rw[hc];change qa*qb+qa*qb*c=qa*qb*(c+1);ring
 let l:Fin qa⊕Fin qc≃Fin (qa*q8):=finSumFinEquiv.trans (finCongr Z)
 let o:Fin qb⊕Fin qd≃Fin (qb*q9):=finSumFinEquiv.trans (finCongr h7)
 let Y:Fin (qa*qb)⊕Fin (qa*qb*(q8*q9-1))≃Fin (qa*qb*(q8*q9)):=finSumFinEquiv.trans (finCongr h9)
 let mid:(Fin qa⊕Fin qc)×(Fin qb⊕Fin qd) ≃
   Fin (qa*qb)⊕Fin (qa*qb*(q8*q9-1)) :=
  { toFun:=fun pq=>match pq with
      | (inl a,inl b)=>inl (finProdFinEquiv (a,b))|(inl a,inr j)=>inr (idxEquiv (inl (a,j)))
      | (inr i,inl b)=>inr (idxEquiv (inr (inl (i,b))))
      | (inr i,inr j)=>inr (idxEquiv (inr (inr (i,j))))
    invFun:=fun w=>match w with
      | inl ab =>
        let p:=finProdFinEquiv.symm ab
        (inl p.1,inl p.2)
      | inr t=>match idxEquiv.symm t with
        | inl (a,j)=>(inl a,inr j)|inr (inl (i,b))=>(inr i,inl b) | inr (inr (i,j))=>(inr i,inr j)
    left_inv:=fun pq=>by rcases pq with⟨a|i,b|j⟩<;>simp only[symm_apply_apply]
    right_inv:=fun w=>by
      rcases w with ab|t
      · exact congrArg inl (finProdFinEquiv.apply_symm_apply ab)
      · dsimp only
        generalize hw:idxEquiv.symm t=u
        rcases u with⟨a,j⟩|⟨i,b⟩|⟨i,j⟩ <;>
          simp only[←hw,apply_symm_apply] }
 let rowPerm:Fin (qa*qb*(q8*q9))≃Fin (qa*qb*(q8*q9)) :=
  Y.symm.trans (mid.symm.trans ((prodCongr l o).trans (aA q8 qa q9 qb)))
 have hid_l:∀{n r:ℕ} (N:Fin (r*(n-1))→Perm (Fin n)) (h:r+r*(n-1)=r*n) (a:Fin r) (y:Fin n),
   ac N ((finSumFinEquiv.trans (finCongr h)) (inl a)) y=y:=by
  intro n r N h a y
  have hlt:((finSumFinEquiv.trans (finCongr h)) (inl a)).1<r:=by
   simp only[trans_apply,finCongr_apply,Fin.val_cast,finSumFinEquiv_apply_left,Fin.val_castAdd]
   exact a.2
  exact dif_pos hlt
 have hid_r:∀{n r:ℕ} (N:Fin (r*(n-1))→Perm (Fin n)) (h:r+r*(n-1)=r*n) (b:Fin (r*(n-1))) (y:Fin n),
   ac N ((finSumFinEquiv.trans (finCongr h)) (inr b)) y=N b y:=by
  intro n r N h b y
  have hv:((finSumFinEquiv.trans (finCongr h)) (inr b)).1=r+b.1:=by
   simp only[trans_apply,finCongr_apply,Fin.val_cast,finSumFinEquiv_apply_right,Fin.val_natAdd]
  have hge:¬((finSumFinEquiv.trans (finCongr h)) (inr b)).1<r:=by omega
  rw[ac,dif_neg hge]
  exact congrArg (fun k:Fin (r*(n-1))=>N k y) (Fin.ext (by change _ - r=b.1;omega))
 have hrow:∀i:Fin (qa*qb*(q8*q9)),ac M i=aJ (ac M1) (ac M2) (rowPerm i):=by
  intro i
  funext x
  obtain⟨⟨qe,qf⟩,rfl⟩:=finProdFinEquiv.surjective x
  obtain⟨w,rfl⟩:=Y.surjective i
  have hrp:(aA q8 qa q9 qb).symm (rowPerm (Y w))=prodCongr l o (mid.symm w):=by
   simp only[rowPerm,trans_apply,symm_apply_apply]
  change ac M (Y w) _ = finProdFinEquiv
   (ac M1 ((aA q8 qa q9 qb).symm (rowPerm (Y w))).1
     (finProdFinEquiv.symm (finProdFinEquiv (qe,qf))).1,
    ac M2 ((aA q8 qa q9 qb).symm (rowPerm (Y w))).2
     (finProdFinEquiv.symm (finProdFinEquiv (qe,qf))).2)
  rw[hrp,finProdFinEquiv.symm_apply_apply]
  rcases w with ab|t
  · obtain⟨⟨a,b⟩,rfl⟩:=finProdFinEquiv.surjective ab
    have hm:mid.symm (inl (finProdFinEquiv (a,b)))=(inl a,inl b) :=
     mid.symm_apply_apply (inl a,inl b)
    rw[hm];change ac M (Y (inl _)) _ = finProdFinEquiv (ac M1 (l (inl a)) qe,ac M2 (o (inl b)) qf)
    rw[hid_l M h9,hid_l M1 Z,hid_l M2 h7]
  · rw[hid_r M h9]
    obtain⟨u,rfl⟩:=idxEquiv.surjective t
    rcases u with⟨a,j⟩|⟨q7,b⟩|⟨q7,j⟩
    · have hm:mid.symm (inr (idxEquiv (inl (a,j))))=(inl a,inr j) :=
        mid.symm_apply_apply (inl a,inr j)
      rw[hm];change M _ _ = finProdFinEquiv (ac M1 (l (inl a)) qe,ac M2 (o (inr j)) qf)
      rw[hid_l M1 Z,hid_r M2 h7];dsimp only[M];rw[idxEquiv.symm_apply_apply]
      simp only[mkPerm,trans_apply,symm_apply_apply,Equiv.prodCongr_apply,
       Prod.map_apply,Equiv.refl_apply]
    · have hm:mid.symm (inr (idxEquiv (inr (inl (q7,b))))) =
         (inr q7,inl b):=mid.symm_apply_apply (inr q7,inl b)
      rw[hm];change M _ _ = finProdFinEquiv (ac M1 (l (inr q7)) qe,ac M2 (o (inl b)) qf)
      rw[hid_r M1 Z,hid_l M2 h7];dsimp only[M];rw[idxEquiv.symm_apply_apply]
      simp only[mkPerm,trans_apply,symm_apply_apply,Equiv.prodCongr_apply,
       Prod.map_apply,Equiv.refl_apply]
    · have hm:mid.symm (inr (idxEquiv (inr (inr (q7,j))))) =
        (inr q7,inr j):=mid.symm_apply_apply (inr q7,inr j)
      rw[hm];change M _ _ = finProdFinEquiv (ac M1 (l (inr q7)) qe,ac M2 (o (inr j)) qf)
      rw[hid_r M1 Z,hid_r M2 h7];dsimp only[M];rw[idxEquiv.symm_apply_apply]
      simp only[mkPerm,trans_apply,symm_apply_apply,Equiv.prodCongr_apply,Prod.map_apply]
 have hbiv_eq:∀j1 j2 p q,bivariateFreq (ac M) j1 j2 p q =
   bivariateFreq (aJ (ac M1) (ac M2)) j1 j2 p q:=by
  intro j1 j2 p q;simp only[bivariateFreq,hrow]
  exact card_bij (fun i _ => rowPerm i) (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
   (fun _ _ _ _ h=>rowPerm.injective h)
   (fun j hj=>⟨rowPerm.symm j,mem_filter.mpr ⟨mem_univ _,by
    simpa only[apply_symm_apply] using(mem_filter.mp hj).2⟩,
    rowPerm.apply_symm_apply j⟩)
 refine⟨fun i=>by rw[hrow i];exact hP.1 (rowPerm i),fun j p => ?_,
  fun j1 j2 d9 p q=>by rw[hbiv_eq,hbiv_eq];exact hP.2.2 j1 j2 d9 p q⟩
 have h1:(univ.filter (fun i=>ac M i j=p)).card =
  bivariateFreq (ac M) j j p p:=by simp only[bivariateFreq,and_self]
 have h2:(univ.filter (fun i=>aJ (ac M1) (ac M2) i j=p)).card =
   bivariateFreq (aJ (ac M1) (ac M2)) j j p p:=by
  simp only[bivariateFreq,and_self]
 rw[h1,hbiv_eq,←h2,hP.2.1 j p]
private def ae {m : ℕ} (p : Perm (Fin m)) (s : Option (Fin m)) : Fin m ⊕ Bool → Fin m ⊕ Bool :=
 match s with
 | none => fun z => match z with
  | inl x => inl (p x) | inr b => inr (!b)
 | some u => fun z => match z with
  | inl x =>
   if x = u then inr false
   else if x = p u then inr true
   else inl (p x)
  | inr false => inl u | inr true => inl (p u)
private theorem aU {m : ℕ} {p : Perm (Fin m)}
  (hp : ∀ x : Fin m, p x ≠ x ∧ p (p x) = x) (s : Option (Fin m)) (z : Fin m ⊕ Bool) :
  ae p s z ≠ z ∧ ae p s (ae p s z) = z := by
 cases s with
 | none =>
  rcases z with x|b
  · exact⟨fun h=>(hp x).1 (inl.inj h),congrArg inl (hp x).2⟩
  · cases b
    · exact⟨fun h=>(by cases h),rfl⟩
    · exact⟨fun h=>(by cases h),rfl⟩
 | some u =>
  have hpu:p u≠u:=(hp u).1
  rcases z with x|b
  · by_cases hxu:x=u
    · subst hxu
      refine⟨fun h => ?_,?_⟩
      · simp only[ae,↓reduceIte]at h;cases h
      · simp only[ae,↓reduceIte]
    · by_cases hxv:x=p u
      · rw[hxv]
        refine⟨fun h => ?_,?_⟩
        · simp only[ae,hpu,↓reduceIte]at h;cases h
        · simp only[ae,hpu,↓reduceIte]
      · have hyu:p x≠u:=fun h=>hxv (by rw[←h,(hp x).2])
        have hyv:p x≠p u:=fun h=>hxu (p.injective h)
        refine⟨fun h => ?_,?_⟩
        · simp only[ae,hxu,hxv,↓reduceIte]at h
          exact(hp x).1 (inl.inj h)
        · simp only[ae,hxu,hxv,hyu,hyv,↓reduceIte,(hp x).2]
  · cases b
    · refine⟨fun h=>(by cases h),?_⟩
      dsimp only[ae];rw[if_pos rfl]
    · refine⟨fun h=>(by cases h),?_⟩
      dsimp only[ae];rw[if_neg hpu,if_pos rfl]
private theorem aI {m : ℕ} {p : Perm (Fin m)}
  (hp : ∀ x : Fin m, p x ≠ x ∧ p (p x) = x) (s : Option (Fin m)) :
  (ae p s (inr false) = inr true ↔ s = none) ∧
  (∀ a : Fin m, ae p s (inl a) = inr false ↔ s = some a) ∧
  (∀ a : Fin m, ae p s (inl a) = inr true ↔ s = some (p a)) ∧
  (∀ a b : Fin m, a ≠ b → (ae p s (inl a) = inl b ↔ p a = b ∧ s ≠ some a ∧ s ≠ some b)) := by
 refine⟨?_,?_,?_,?_⟩
 · cases s
   · exact⟨fun _ => rfl,fun _ => rfl⟩
   · exact⟨fun h=>(by cases h),fun h=>(by cases h)⟩
 · intro a
   cases s with
   | none=>exact⟨fun h=>(by cases h),fun h=>(by cases h)⟩
   | some u =>
    by_cases h:a=u
    · subst h;exact⟨fun _ => rfl,fun _=>by simp only[ae,↓reduceIte]⟩
    · refine⟨fun hc => ?_,fun hc=>absurd (Option.some.inj hc).symm h⟩
      dsimp only[ae]at hc;rw[if_neg h]at hc
      split_ifs at hc
      cases hc
 · intro a
   cases s with
   | none=>exact⟨fun h=>(by cases h),fun h=>(by cases h)⟩
   | some u =>
    have hiff:a=p u↔u=p a:=⟨fun h=>by rw[h,(hp u).2],fun h=>by rw[h,(hp a).2]⟩
    by_cases h1:a=u
    · subst h1
      refine⟨fun hc => ?_,fun hc=>absurd (Option.some.inj hc).symm (hp a).1⟩
      simp only[ae,↓reduceIte]at hc;cases hc
    · by_cases h2:a=p u
      · exact⟨fun _ => congrArg some (hiff.mp h2),fun _=>by dsimp only[ae];rw[if_neg h1,if_pos h2]⟩
      · refine⟨fun hc => ?_,fun hc=>absurd (hiff.mpr (Option.some.inj hc)) h2⟩
        dsimp only[ae]at hc;rw[if_neg h1,if_neg h2]at hc;cases hc
 · intro a b _
   cases s with
   | none =>
    exact⟨fun h=>⟨inl.inj h,fun c=>(by cases c),fun c=>(by cases c)⟩,fun h=>congrArg inl h.1⟩
   | some u =>
    by_cases h1:a=u
    · subst h1
      refine⟨fun hc => ?_,fun hc=>False.elim (hc.2.1 rfl)⟩
      simp only[ae,↓reduceIte]at hc;cases hc
    · by_cases h2:a=p u
      · have hu:u=p a:=by rw[h2,(hp u).2]
        refine⟨fun hc => ?_,fun⟨l,_,hub⟩=>False.elim (hub (congrArg some (hu.trans l)))⟩
        dsimp only[ae]at hc;rw[if_neg h1,if_pos h2]at hc;cases hc
      · simp only[ae,h1,h2,↓reduceIte,inl.injEq]
        exact⟨fun l=>⟨l,fun c=>h1 (Option.some.inj c).symm,
          fun c=>h2 (by rw[Option.some.inj c,←l,(hp a).2])⟩,
         fun h=>h.1⟩
private theorem bX {n : ℕ} {β : Type*} [Fintype β]
  (P : Fin n → β → Prop) [∀ i s, Decidable (P i s)] :
  (univ.filter (fun p : Fin n × β => P p.1 p.2)).card =
   ∑ i : Fin n, (univ.filter (fun s : β => P i s)).card := by
 simp only[card_filter,←Finset.univ_product_univ,sum_product]
private theorem aP {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
  (P : Fin n → Prop) [DecidablePred P] (f : Fin n → β) :
  (univ.filter (fun is : Fin n × β => P is.1 ∧ is.2 = f is.1)).card = (univ.filter P).card := by
 rw[bX (fun i (s : β)=>P i∧s=f i)]
 have hs:∀i:Fin n,(univ.filter (fun s : β => P i∧s=f i)).card = if P i then 1 else 0:=by
  intro i
  by_cases h:P i
  · simp only[h,true_and,↓reduceIte,Finset.filter_eq',mem_univ,card_singleton]
  · simp only[h,false_and,↓reduceIte,Finset.filter_false,card_empty]
 simp only[hs,←sum_filter,sum_const,smul_eq_mul,mul_one]
private theorem ds {m r : ℕ} (hm : 2 ≤ m) {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M)
    (a b : Fin m ⊕ Bool) (l : a ≠ b) :
    (univ.filter (fun is : Fin (r * (m - 1)) × Option (Fin m) =>
      ae (M is.1) is.2 a = b)).card = (m - 1) * r := by
  have hflip:∀x y:Fin m⊕Bool,(univ.filter (fun is:Fin (r*(m-1))×Option (Fin m) =>
        ae (M is.1) is.2 x=y)).card =
      (univ.filter (fun is:Fin (r*(m-1))×Option (Fin m)=>ae (M is.1) is.2 y=x)).card:=by
    intro x y;congr 1;ext is;simp only[mem_filter,mem_univ,true_and]
    exact⟨fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 x).2,
      fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 y).2⟩
  have hxy:(univ.filter (fun is:Fin (r*(m-1))×Option (Fin m) =>
      ae (M is.1) is.2 (inr false)=inr true)).card=(m-1)*r:=by
    have he:∀is:Fin (r*(m-1))×Option (Fin m),
        ae (M is.1) is.2 (inr false)=inr true↔True∧is.2=none:=fun is =>
      ((aI (hM.1 is.1) is.2).1).trans ⟨fun h=>⟨trivial,h⟩,fun h=>h.2⟩
    simp only[he]
    rw[aP (fun _ => True) (fun _ => none),filter_true_of_mem (fun _ _ => trivial),
      card_univ,Fintype.card_fin,mul_comm]
  have hold_b:∀(u:Fin m) (c:Bool),(univ.filter (fun is:Fin (r*(m-1))×Option (Fin m) =>
        ae (M is.1) is.2 (inl u)=inr c)).card=(m-1)*r:=by
    intro u c;cases c
    · have he:∀is:Fin (r*(m-1))×Option (Fin m),
          ae (M is.1) is.2 (inl u)=inr false↔True∧is.2=some u:=fun is =>
        ((aI (hM.1 is.1) is.2).2.1 u).trans ⟨fun h=>⟨trivial,h⟩,fun h=>h.2⟩
      simp only[he]
      rw[aP (fun _ => True) (fun _ => some u),filter_true_of_mem (fun _ _ => trivial),
        card_univ,Fintype.card_fin,mul_comm]
    · have he:∀is:Fin (r*(m-1))×Option (Fin m),ae (M is.1) is.2 (inl u)=inr true ↔
            True∧is.2=some (M is.1 u):=fun is =>
        ((aI (hM.1 is.1) is.2).2.2.1 u).trans ⟨fun h=>⟨trivial,h⟩,fun h=>h.2⟩
      simp only[he]
      rw[aP (fun _ => True) (fun i=>some (M i u)),filter_true_of_mem (fun _ _ => trivial),
        card_univ,Fintype.card_fin,mul_comm]
  rcases a with u|b₁<;>rcases b with v|b₂
  · have huv:u≠v:=fun h=>l (congrArg inl h)
    have he:∀is:Fin (r*(m-1))×Option (Fin m),ae (M is.1) is.2 (inl u)=inl v ↔
          M is.1 u=v∧is.2≠some u∧is.2≠some v:=fun is =>
      (aI (hM.1 is.1) is.2).2.2.2 u v huv
    simp only[he];rw[bX (fun i (s:Option (Fin m))=>M i u=v∧s≠some u∧s≠some v)]
    have hsc:(univ.filter (fun s:Option (Fin m)=>s≠some u∧s≠some v)).card=m-1:=by
      have hset:univ.filter (fun s:Option (Fin m)=>s≠some u∧s≠some v) =
          (univ.erase (some u)).erase (some v):=by
        ext s;simp only[mem_filter,mem_univ,true_and,mem_erase,and_comm]
      have hne:(some v:Option (Fin m))≠some u:=fun h=>huv (Option.some.inj h).symm
      rw[hset,card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]
      omega
    have hs:∀i,(univ.filter (fun s:Option (Fin m) =>
        M i u=v∧s≠some u∧s≠some v)).card = if M i u=v then m-1 else 0:=by
      intro i
      by_cases h:M i u=v
      · simp only[h,true_and,↓reduceIte,hsc]
      · simp only[h,false_and,↓reduceIte,Finset.filter_false,card_empty]
    simp only[hs,←sum_filter,sum_const,hM.2.1 u v huv,smul_eq_mul,mul_comm]
  · exact hold_b u b₂
  · rw[hflip];exact hold_b v b₁
  · cases b₁<;>cases b₂
    · exact absurd rfl l
    · exact hxy
    · rw[hflip];exact hxy
    · exact absurd rfl l
private theorem cA {m r : ℕ} {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M)
    (a b c d : Fin m ⊕ Bool)
    (Z : a ≠ b) (Y : a ≠ c) (e7 : a ≠ d) (o : b ≠ c) (e6 : b ≠ d) (d9 : c ≠ d)
    (ee : (∃ t, a = inr t) ∨ (∃ t, b = inr t) ∨ (∃ t, c = inr t) ∨ (∃ t, d = inr t)) :
    (univ.filter (fun is : Fin (r * (m - 1)) × Option (Fin m) =>
      ae (M is.1) is.2 a = b ∧ ae (M is.1) is.2 c = d)).card = r := by
  let Q:Fin m⊕Bool→Fin m⊕Bool→Fin m⊕Bool→Fin m⊕Bool→ℕ:=fun x y z w =>
    (univ.filter (fun is:Fin (r*(m-1))×Option (Fin m) =>
      ae (M is.1) is.2 x=y∧ae (M is.1) is.2 z=w)).card
  have hf1:∀x y z w,Q x y z w=Q y x z w:=fun x y z w=>by
    dsimp only[Q];congr 1;ext is;simp only[mem_filter,mem_univ,true_and]
    exact and_congr_left' ⟨fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 x).2,
      fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 y).2⟩
  have hf2:∀x y z w,Q x y z w=Q x y w z:=fun x y z w=>by
    dsimp only[Q];congr 1;ext is;simp only[mem_filter,mem_univ,true_and]
    exact and_congr_right' ⟨fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 z).2,
      fun h=>by rw[←h];exact(aU (hM.1 is.1) is.2 w).2⟩
  have hcm:∀x y z w,Q x y z w=Q z w x y:=fun x y z w=>by
    dsimp only[Q];congr 1;ext is;simp only[mem_filter,mem_univ,true_and,and_comm]
  have hone:∀(u v w:Fin m) (t:Bool),u≠v→u≠w→v≠w→Q (inl u) (inl v) (inl w) (inr t)=r:=by
    intro u v w t l e9 e8;dsimp only[Q]
    cases t
    · have he:∀is:Fin (r*(m-1))×Option (Fin m),(ae (M is.1) is.2 (inl u)=inl v ∧
            ae (M is.1) is.2 (inl w)=inr false) ↔
            M is.1 u=v∧is.2=some w:=fun is=>by
        rcases aI (hM.1 is.1) is.2 with⟨_,h2,_,h4⟩
        rw[h4 u v l,h2 w]
        exact⟨fun⟨⟨p1,_,_⟩,p2⟩=>⟨p1,p2⟩,fun⟨p1,p2⟩ =>
          ⟨⟨p1,by rw[p2];exact fun h=>e9 (Option.some.inj h).symm,
            by rw[p2];exact fun h=>e8 (Option.some.inj h).symm⟩,p2⟩⟩
      simp only[he];rw[aP (fun i=>M i u=v) (fun _ => some w),hM.2.1 u v l]
    · have he:∀is:Fin (r*(m-1))×Option (Fin m),(ae (M is.1) is.2 (inl u)=inl v ∧
            ae (M is.1) is.2 (inl w)=inr true) ↔
            M is.1 u=v∧is.2=some (M is.1 w):=fun is=>by
        rcases aI (hM.1 is.1) is.2 with⟨_,_,h3,h4⟩
        rw[h4 u v l,h3 w]
        refine⟨fun⟨⟨p1,_,_⟩,p2⟩=>⟨p1,p2⟩,fun⟨p1,p2⟩=>⟨⟨p1,?_,?_⟩,p2⟩⟩
        · rw[p2];intro h
          have e:=congrArg (M is.1) (Option.some.inj h);rw[(hM.1 is.1 w).2,p1]at e;exact e8 e.symm
        · rw[p2];intro h;exact e9 ((M is.1).injective (p1.trans (Option.some.inj h).symm))
      simp only[he];rw[aP (fun i=>M i u=v) (fun i=>some (M i w)),hM.2.1 u v l]
  have htwo1:∀(u v:Fin m) (t₁ t₂ : Bool),u≠v→t₁ ≠ t₂ → Q (inl u) (inl v) (inr t₁) (inr t₂)=r:=by
    intro u v t₁ t₂ l ht
    have hbase:Q (inl u) (inl v) (inr false) (inr true)=r:=by
      dsimp only[Q]
      have he:∀is:Fin (r*(m-1))×Option (Fin m),(ae (M is.1) is.2 (inl u)=inl v ∧
            ae (M is.1) is.2 (inr false)=inr true) ↔
            M is.1 u=v∧is.2=none:=fun is=>by
        rcases aI (hM.1 is.1) is.2 with⟨h1,_,_,h4⟩
        rw[h4 u v l,h1]
        exact⟨fun⟨⟨p1,_,_⟩,p2⟩=>⟨p1,p2⟩,fun⟨p1,p2⟩ =>
            ⟨⟨p1,(by rw[p2];intro h;cases h),(by rw[p2];intro h;cases h)⟩,p2⟩⟩
      simp only[he];rw[aP (fun i=>M i u=v) (fun _ => none),hM.2.1 u v l]
    cases t₁<;>cases t₂
    · exact absurd rfl ht
    · exact hbase
    · rw[hf2];exact hbase
    · exact absurd rfl ht
  have htwo2:∀(u v:Fin m) (t₁ t₂ : Bool),u≠v→t₁ ≠ t₂ → Q (inl u) (inr t₁) (inl v) (inr t₂)=r:=by
    intro u v t₁ t₂ l ht
    have hbase:∀x y:Fin m,x≠y→Q (inl x) (inr false) (inl y) (inr true)=r:=by
      intro x y ef;dsimp only[Q]
      have he:∀is:Fin (r*(m-1))×Option (Fin m),(ae (M is.1) is.2 (inl x)=inr false ∧
            ae (M is.1) is.2 (inl y)=inr true) ↔
            M is.1 y=x∧is.2=some x:=fun is=>by
        rcases aI (hM.1 is.1) is.2 with⟨_,h2,h3,_⟩
        rw[h2 x,h3 y]
        exact⟨fun⟨p1,p2⟩=>⟨Option.some.inj (p2.symm.trans p1),p1⟩,
          fun⟨p1,p2⟩=>⟨p2,p2.trans (congrArg some p1.symm)⟩⟩
      simp only[he];rw[aP (fun i=>M i y=x) (fun _ => some x),hM.2.1 y x (Ne.symm ef)]
    cases t₁<;>cases t₂
    · exact absurd rfl ht
    · exact hbase u v l
    · rw[hcm];exact hbase v u (Ne.symm l)
    · exact absurd rfl ht
  have h3bool:∀t₁ t₂ t₃ : Bool,inr (α := Fin m) t₁ ≠ inr t₂ →
      inr (α := Fin m) t₁ ≠ inr t₃ → inr (α := Fin m) t₂ ≠ inr t₃ → False:=by
    intro t₁ t₂ t₃ h12 h13 h23
    cases t₁<;>cases t₂<;>cases t₃ <;>
      first|exact h12 rfl|exact h13 rfl|exact h23 rfl
  have il:∀{x y:Fin m},inl (β := Bool) x≠inl y→x≠y:=fun h e=>h (congrArg inl e)
  have ir:∀{x y:Bool},inr (α := Fin m) x≠inr y→x≠y:=fun h e=>h (congrArg inr e);change Q a b c d=r
  rcases a with u|t₁<;>rcases b with v|t₂<;>rcases c with w|t₃<;>rcases d with z|t₄
  · rcases ee with⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩<;>cases h
  · exact hone u v w t₄ (il Z) (il Y)
      (il o)
  · rw[hf2];exact hone u v z t₃ (il Z) (il e7)
      (il e6)
  · exact htwo1 u v t₃ t₄ (il Z) (ir d9)
  · rw[hcm];exact hone w z u t₂ (il d9) (il (Ne.symm Y))
      (il (Ne.symm e7))
  · exact htwo2 u w t₂ t₄ (il Y) (ir e6)
  · rw[hf2];exact htwo2 u z t₂ t₃ (il e7) (ir o)
  · exact False.elim (h3bool t₂ t₃ t₄ o e6 d9)
  · rw[hcm,hf2];exact hone w z v t₁ (il d9)
      (il (Ne.symm o)) (il (Ne.symm e6))
  · rw[hf1];exact htwo2 v w t₁ t₄ (il o) (ir e7)
  · rw[hf1,hf2];exact htwo2 v z t₁ t₃ (il e6) (ir Y)
  · exact False.elim (h3bool t₁ t₃ t₄ Y e7 d9)
  · rw[hcm];exact htwo1 w z t₁ t₂ (il d9) (ir Z)
  · exact False.elim (h3bool t₁ t₂ t₄ Z e7 e6)
  · exact False.elim (h3bool t₁ t₂ t₃ Z Y o)
  · exact False.elim (h3bool t₁ t₂ t₃ Z Y o)
private theorem dD {m r : ℕ} {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M)
  (a b c d : Fin m)
  (Z : a ≠ b) (Y : a ≠ c) (e8 : a ≠ d) (e7 : b ≠ c) (o : b ≠ d) (l : c ≠ d) :
  (univ.filter (fun is : Fin (r * (m - 1)) × Option (Fin m) => ae (M is.1) is.2 (inl a) = inl b ∧
   ae (M is.1) is.2 (inl c) = inl d)).card =
  (univ.filter (fun is : Fin (r * (m - 1)) × Option (Fin m) => ae (M is.1) is.2 (inl a) = inl c ∧
   ae (M is.1) is.2 (inl b) = inl d)).card := by
 let F:Finset (Option (Fin m)):={some a,some b,some c,some d}
 have heval:∀u v w z:Fin m,u≠v→w≠z→({some u,some v,some w,some z}:Finset (Option (Fin m)))=F →
   (univ.filter (fun is:Fin (r*(m-1))×Option (Fin m)=>ae (M is.1) is.2 (inl u)=inl v ∧
    ae (M is.1) is.2 (inl w)=inl z)).card =
   (univ\F).card*(univ.filter (fun i=>M i u=v∧M i w=z)).card:=by
  intro u v w z e6 d9 hF
  have he:∀is:Fin (r*(m-1))×Option (Fin m),(ae (M is.1) is.2 (inl u)=inl v ∧
     ae (M is.1) is.2 (inl w)=inl z) ↔
     (M is.1 u=v∧M is.1 w=z)∧is.2 ∉ F:=fun is=>by
   rcases aI (hM.1 is.1) is.2 with⟨_,_,_,h4⟩
   rw[h4 u v e6,h4 w z d9,←hF];simp only[mem_insert,mem_singleton,not_or]
   exact⟨fun⟨⟨p1,p2,p3⟩,⟨q1,q2,q3⟩⟩=>⟨⟨p1,q1⟩,p2,p3,q2,q3⟩,
    fun⟨⟨p1,q1⟩,p2,p3,q2,q3⟩=>⟨⟨p1,p2,p3⟩,⟨q1,q2,q3⟩⟩⟩
  simp only[he];rw[bX (fun i (s:Option (Fin m))=>(M i u=v∧M i w=z)∧s ∉ F)]
  have hs:∀i,(univ.filter (fun s:Option (Fin m)=>(M i u=v∧M i w=z)∧s ∉ F)).card =
    if M i u=v∧M i w=z then(univ\F).card else 0:=by
   intro i
   by_cases h:M i u=v∧M i w=z
   · simp only[h,true_and,↓reduceIte]
     congr 1;ext s
     simp only[mem_filter,Finset.mem_sdiff,mem_univ,true_and]
   · simp only[h,false_and,↓reduceIte,Finset.filter_false,card_empty]
  simp only[hs,←sum_filter,sum_const,smul_eq_mul,mul_comm]
 have hF2:({some a,some c,some b,some d}:Finset (Option (Fin m)))=F:=by
  ext s;simp only[F,mem_insert,mem_singleton]
  exact⟨fun h=>h.elim Or.inl fun h=>h.elim (fun e=>Or.inr (Or.inr (Or.inl e)))
    fun h=>h.elim (fun e=>Or.inr (Or.inl e)) (fun e=>Or.inr (Or.inr (Or.inr e))),
   fun h=>h.elim Or.inl fun h=>h.elim (fun e=>Or.inr (Or.inr (Or.inl e)))
    fun h=>h.elim (fun e=>Or.inr (Or.inl e)) (fun e=>Or.inr (Or.inr (Or.inr e)))⟩
 rw[heval a b c d Z l rfl,heval a c b d Y o hF2,hM.2.2 a b c d Z Y e8 e7 o l]
private theorem dt {m r : ℕ} {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M)
  (d9 : Injective M) :
  Injective (fun is : Fin (r * (m - 1)) × Option (Fin m) => ae (M is.1) is.2) := by
 rintro⟨l,Y⟩ ⟨o,Z⟩ h
 have hf:=congrFun h
 have hs:Y=Z:=by
  have hx:=hf (inr false)
  cases Y<;>cases Z
  · rfl
  · cases hx
  · cases hx
  · exact congrArg some (inl.inj hx)
 subst hs
 have hi:M l=M o:=by
  ext x
  cases Y with
  | none=>exact congrArg Fin.val (inl.inj (hf (inl x)))
  | some u =>
   have hvu:M l u=M o u:=inl.inj (hf (inr true))
   by_cases hxu:x=u
   · rw[hxu,hvu]
   · by_cases hxv:x=M l u
     · have h1:M l x=u:=by rw[hxv,(hM.1 l u).2]
       have h2:M o x=u:=by rw[hxv,hvu,(hM.1 o u).2]
       rw[h1,h2]
     · have h7:x≠M o u:=hvu▸hxv
       have hx:=hf (inl x);simp only[ae,hxu,hxv,h7,↓reduceIte]at hx
       exact congrArg Fin.val (inl.inj hx)
 exact Prod.ext (d9 hi) rfl
private theorem cK {m r : ℕ} (hm : 2 ≤ m)
  {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M) :
  ∃ (M' : Fin (((m - 1) * r) * (m + 2 - 1)) → Perm (Fin (m + 2)))
   (idx : Fin (r * (m - 1)) × Option (Fin m) ≃ Fin (((m - 1) * r) * (m + 2 - 1)))
   (vEq : Fin m ⊕ Bool ≃ Fin (m + 2)),
   IsQBF (m + 2) ((m - 1) * r) M' ∧ (Injective M → Injective M') ∧
   (∀ x : Fin m, (vEq (inl x)).1 = x.1) ∧ (vEq (inr false)).1 = m ∧
   (vEq (inr true)).1 = m + 1 ∧
   (∀ is z, vEq.symm (M' (idx is) (vEq z)) = ae (M is.1) is.2 z) := by
 let vEq:Fin m⊕Bool≃Fin (m+2):=(sumCongr (Equiv.refl (Fin m))
  { toFun:=fun b:Bool=>if b then(⟨1,by omega⟩:Fin 2)else⟨0,by omega⟩
    invFun:=fun i=>if i.1=1 then true else false
    left_inv:=fun b=>by cases b<;>rfl
    right_inv:=fun i=>Fin.ext (by
      rcases i with⟨_|_|k,hk⟩<;>[rfl;rfl;omega]) }).trans finSumFinEquiv
 let sEq:Option (Fin m)≃Fin (m+1) :=
  { toFun:=fun s=>match s with
      | none=>⟨m,by omega⟩
      | some u=>⟨u.1,by omega⟩
    invFun:=fun k=>if hk:k.1<m then some ⟨k.1,hk⟩ else none
    left_inv:=fun s=>by
      cases s with
      | none=>simp only[lt_self_iff_false,↓reduceDIte] | some u=>simp only[u.2,↓reduceDIte,Fin.eta]
    right_inv:=fun k=>by
      by_cases hk:k.1<m
      · simp only[hk,↓reduceDIte]
      · simp only[hk,↓reduceDIte];exact Fin.ext (by dsimp only;omega) }
 have hcard:(r*(m-1))*(m+1)=((m-1)*r)*(m+2-1):=by change(r*(m-1))*(m+1)=((m-1)*r)*(m+1);ring
 let idx:Fin (r*(m-1))×Option (Fin m)≃Fin (((m-1)*r)*(m+2-1)) :=
  (prodCongr (Equiv.refl _) sEq).trans (finProdFinEquiv.trans (finCongr hcard))
 let mkP:Fin (r*(m-1))×Option (Fin m)→Perm (Fin (m+2)):=fun is =>
  let sp:Perm (Fin m⊕Bool) :=
   { toFun:=ae (M is.1) is.2
     invFun:=ae (M is.1) is.2
     left_inv:=fun z=>(aU (hM.1 is.1) is.2 z).2
     right_inv:=fun z=>(aU (hM.1 is.1) is.2 z).2 }
  vEq.symm.trans (sp.trans vEq)
 let M':Fin (((m-1)*r)*(m+2-1))→Perm (Fin (m+2)):=fun t=>mkP (idx.symm t)
 have hmeq:∀(is:Fin (r*(m-1))×Option (Fin m)) (x y:Fin (m+2)),
   mkP is x=y↔ae (M is.1) is.2 (vEq.symm x)=vEq.symm y:=fun is x y=>by
  simp only[mkP,trans_apply,coe_fn_mk,eq_symm_apply]
 have hcbij:∀P:Fin (r*(m-1))×Option (Fin m)→Prop,[DecidablePred P] →
   (univ.filter (fun t=>P (idx.symm t))).card=(univ.filter P).card :=
  fun P _ => card_bij (fun t _ => idx.symm t)
   (fun t ht=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩)
   (fun _ _ _ _ h=>idx.symm.injective h)
   (fun is his=>⟨idx is,mem_filter.mpr ⟨mem_univ _,by
    simpa only[symm_apply_apply] using(mem_filter.mp his).2⟩,
    idx.symm_apply_apply is⟩)
 refine⟨M',idx,vEq,⟨fun t x => ?_,fun a b l => ?_,fun a b c d l e6 d9 Z Y o => ?_⟩,
  fun hinj t₁ t₂ ht => ?_,
  fun x=>by simp only[vEq,trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
   Equiv.refl_apply,finSumFinEquiv_apply_left,Fin.val_castAdd],
  by simp only[vEq,trans_apply,Equiv.sumCongr_apply,Sum.map_inr,coe_fn_mk,
   Bool.false_eq_true,↓reduceIte,finSumFinEquiv_apply_right,Fin.val_natAdd,add_zero],
  by simp only[vEq,trans_apply,Equiv.sumCongr_apply,Sum.map_inr,coe_fn_mk,
   ↓reduceIte,finSumFinEquiv_apply_right,Fin.val_natAdd],
  fun is z=>by
   simp only[M',idx.symm_apply_apply,mkP,trans_apply,coe_fn_mk,vEq.symm_apply_apply]⟩
 · rcases aU (hM.1 (idx.symm t).1) (idx.symm t).2 (vEq.symm x)with⟨h1,h2⟩
   refine⟨fun h=>h1 ((hmeq _ x x).mp h),?_⟩
   simp only[M',mkP,trans_apply,coe_fn_mk,symm_apply_apply,h2,apply_symm_apply]
 · simp only[M',hmeq]
   rw[hcbij (fun is=>ae (M is.1) is.2 (vEq.symm a)=vEq.symm b)]
   exact ds hm hM (vEq.symm a) (vEq.symm b) (vEq.symm.injective.ne l)
 · simp only[M',hmeq]
   rw[hcbij (fun is=>ae (M is.1) is.2 (vEq.symm a)=vEq.symm b ∧
     ae (M is.1) is.2 (vEq.symm c)=vEq.symm d),
    hcbij (fun is=>ae (M is.1) is.2 (vEq.symm a)=vEq.symm c ∧
     ae (M is.1) is.2 (vEq.symm b)=vEq.symm d)]
   rcases ha:vEq.symm a with u|t₁<;>rcases hb:vEq.symm b with v|t₂ <;>
    rcases hc:vEq.symm c with w|t₃<;>rcases hd:vEq.symm d with z|t₄
   · exact dD hM u v w z
      (fun e=>vEq.symm.injective.ne l (ha.trans ((congrArg inl e).trans hb.symm)))
      (fun e=>vEq.symm.injective.ne e6 (ha.trans ((congrArg inl e).trans hc.symm)))
      (fun e=>vEq.symm.injective.ne d9 (ha.trans ((congrArg inl e).trans hd.symm)))
      (fun e=>vEq.symm.injective.ne Z (hb.trans ((congrArg inl e).trans hc.symm)))
      (fun e=>vEq.symm.injective.ne Y (hb.trans ((congrArg inl e).trans hd.symm)))
      (fun e=>vEq.symm.injective.ne o (hc.trans ((congrArg inl e).trans hd.symm)))
   all_goals
    rw[←ha,←hb,←hc,←hd]
    rw[cA hM _ _ _ _
      (vEq.symm.injective.ne l) (vEq.symm.injective.ne e6) (vEq.symm.injective.ne d9)
      (vEq.symm.injective.ne Z) (vEq.symm.injective.ne Y) (vEq.symm.injective.ne o),cA hM _ _ _ _
      (vEq.symm.injective.ne e6) (vEq.symm.injective.ne l) (vEq.symm.injective.ne d9)
      (vEq.symm.injective.ne (Ne.symm Z)) (vEq.symm.injective.ne o)
      (vEq.symm.injective.ne Y)]
    · first
      | exact Or.inl ⟨_,ha⟩|exact Or.inr (Or.inr (Or.inl ⟨_,hb⟩))
      | exact Or.inr (Or.inl ⟨_,hc⟩)|exact Or.inr (Or.inr (Or.inr ⟨_,hd⟩))
    · first
      | exact Or.inl ⟨_,ha⟩|exact Or.inr (Or.inl ⟨_,hb⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_,hc⟩))|exact Or.inr (Or.inr (Or.inr ⟨_,hd⟩))
 · have hfn:ae (M (idx.symm t₁).1) (idx.symm t₁).2=ae (M (idx.symm t₂).1) (idx.symm t₂).2:=by
     funext z
     have hz:=congrArg (fun p:Perm (Fin (m+2))=>vEq.symm (p (vEq z))) ht
     simpa only[M',mkP,trans_apply,coe_fn_mk,symm_apply_apply] using hz
   exact idx.symm.injective (dt hM hinj hfn)
private theorem ch {m r : ℕ} (hm : 2 ≤ m)
  {M : Fin (r * (m - 1)) → Perm (Fin m)} (hM : IsQBF m r M) :
  ∃ M' : Fin (((m - 1) * r) * (m + 2 - 1)) → Perm (Fin (m + 2)),
   IsQBF (m + 2) ((m - 1) * r) M' ∧ (Injective M → Injective M') :=
 let ⟨M', _, _, h1, h2, _⟩ := cK hm hM; ⟨M', h1, h2⟩
private theorem cE {n c : ℕ} (hn : 4 ≤ n) (he : Even n)
    {M : Fin (c * (n - 3) * (n - 1)) → Perm (Fin n)} (hM : IsHyperfactorization n c M) :
    IsQBF n (c * (n - 3)) M := by
  refine⟨hM.1,fun a b Z => ?_,fun a b u v Z e8 hav e7 e6 d9 => ?_⟩
  · have hsum:∑x∈(univ.erase a).erase b,∑y∈((univ.erase a).erase b).erase x,
          (univ.filter (fun i=>M i a=b∧M i x=y)).card =
        (n-2)*(univ.filter (fun i=>M i a=b)).card:=by
      have hswap:∑x∈(univ.erase a).erase b,∑y∈((univ.erase a).erase b).erase x,
            (univ.filter (fun i=>M i a=b∧M i x=y)).card =
          ∑x∈(univ.erase a).erase b,(univ.filter (fun i=>M i a=b)).card:=by
        refine sum_congr rfl fun x hx => ?_
        simp only[mem_erase,mem_univ,and_true]at hx;rw[←card_biUnion]
        · congr 1;ext i
          simp only[mem_biUnion,mem_erase,mem_univ,and_true,mem_filter,true_and]
          refine⟨fun⟨_,_,h,_⟩=>h,fun h=>⟨M i x,⟨(hM.1 i x).1,?_,?_⟩,h,rfl⟩⟩
          · intro e;exact hx.2 ((M i).injective (e.trans h.symm))
          · intro e;exact hx.1 ((hM.1 i x).2.symm.trans (by rw[e,h]))
        · intro y1 _ y2 _ hy
          refine disjoint_left.mpr fun i o Y => ?_
          simp only[mem_filter,mem_univ,true_and]at o Y;exact hy (o.2.symm.trans Y.2)
      have hc:((univ.erase a).erase b).card=n-2:=by
        rw[card_erase_of_mem (mem_erase.mpr ⟨(Ne.symm Z),mem_univ _⟩),
          card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        omega
      rw[hswap,sum_const,hc,smul_eq_mul]
    have hval:∑x∈(univ.erase a).erase b,∑y∈((univ.erase a).erase b).erase x,
          (univ.filter (fun i=>M i a=b∧M i x=y)).card =
        (n-2)*((n-3)*c):=by
      have l:((univ.erase a).erase b).card=n-2:=by
        rw[card_erase_of_mem (mem_erase.mpr ⟨(Ne.symm Z),mem_univ _⟩),
          card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        omega
      have hinner:∀x∈(univ.erase a).erase b,∑y∈((univ.erase a).erase b).erase x,
            (univ.filter (fun i=>M i a=b∧M i x=y)).card=(n-3)*c:=by
        intro x hx;have hmx:=hx;simp only[mem_erase,mem_univ,and_true]at hmx
        have heq:∀y∈((univ.erase a).erase b).erase x,
            (univ.filter (fun i=>M i a=b∧M i x=y)).card=c:=by
          intro y hy;simp only[mem_erase,mem_univ,and_true]at hy
          exact hM.2 a b x y Z (Ne.symm hmx.2) (Ne.symm hy.2.2)
            (Ne.symm hmx.1) (Ne.symm hy.2.1) (Ne.symm hy.1)
        rw[sum_congr rfl heq,sum_const,
          card_erase_of_mem hx,l,smul_eq_mul,show n-2-1=n-3 from by omega]
      rw[sum_congr rfl hinner,sum_const,l,smul_eq_mul]
    have _ := he;rw[hval,mul_comm (n-3) c]at hsum
    exact Nat.eq_of_mul_eq_mul_left (by omega) hsum.symm
  · rw[hM.2 a b u v Z e8 hav e7 e6 d9,hM.2 a u b v e8 Z hav (Ne.symm e7) d9 e6]
end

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
  refine⟨?_,bA,?_,?_,?_,?_,?_⟩
  · intro n r hn M hfpf
    rw[aL hn M hfpf]
    constructor
    · intro hU
      refine⟨ac M,hU,fun i hi j=>dif_pos hi,fun i t hit j => ?_⟩
      have hge:¬i.1<r:=by omega
      simp only[ac,hge,↓reduceDIte]
      have ht:(⟨i.1-r,by omega⟩:Fin (r*(n-1)))=t:=Fin.ext (by dsimp only;omega);rw[ht]
    · rintro⟨A,hU,hid,hM⟩
      have heq:A=ac M:=by
        ext i j
        by_cases hi:i.1<r
        · rw[hid i hi j,ac,dif_pos hi]
        · have hsub:i.1-r<r*(n-1):=by
            have hi2:=i.2
            cases n with|zero=>omega|succ a =>
              simp only[Nat.add_sub_cancel];have : r*(a+1)=r+r*a:=by ring
              omega
          rw[hM i ⟨i.1-r,hsub⟩ (by dsimp only;omega) j,ac,dif_neg hi]
      exact heq▸hU
  · rintro n₁ r₁ n₂ r₂ hn₁ hn₂ ⟨M₁,h₁⟩ ⟨M₂,h₂⟩;exact bB hn₁ hn₂ h₁ h₂
  · rintro n r hn ⟨M,hM⟩
    obtain⟨M₂,hM₂,_⟩:=bA
    have h:=bB (by omega) hn hM₂ hM;rwa[one_mul]at h
  · intro m r hm M hM;exact ch hm hM
  · intro n c hn he M hM;exact cE hn he hM
  · intro s hs
    have hpow:2≤2^s:=by
      calc 2=2^1:=(pow_one 2).symm
        _ ≤ 2^s:=Nat.pow_le_pow_right (by omega) hs
    refine⟨by omega,fun c hc=>Nat.le_mul_of_pos_left _ (by omega),?_⟩
    obtain⟨M₂,hM₂,_⟩:=bA
    have h4:∃M : Fin (1*(4-1))→Equiv.Perm (Fin 4),IsQBF 4 1 M:=bB (by omega) (by omega) hM₂ hM₂
    obtain⟨M₄,hM₄⟩:=h4
    have h6:∃M : Fin (3*(6-1))→Equiv.Perm (Fin 6),IsQBF 6 3 M:=by
      obtain⟨M₆,hM₆,_⟩:=ch (by omega) hM₄;exact⟨M₆,hM₆⟩
    have hind:∀t:ℕ,∃M : Fin (3*(6*2^t-1))→Equiv.Perm (Fin (6*2^t)),IsQBF (6*2^t) 3 M:=by
      intro t
      induction t with
      | zero=>exact h6
      | succ t ih =>
        obtain⟨Mt,hMt⟩:=ih
        have hgt:2≤6*2^t:=by have:=Nat.one_le_two_pow (n:=t);omega
        have h2:=bB (by omega) hgt hM₂ hMt;have heq:2*(6*2^t)=6*2^(t+1):=by ring
        rwa[one_mul,heq]at h2
    exact hind s
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private def aK : ℕ → ℕ → ℕ
 | 0, _ => 1
 | fuel + 1, m =>
  if m ≤ 2 then 1
  else if m % 4 = 0 then aK fuel (m / 2)
  else (m - 3) * aK fuel ((m - 2) / 2)
private theorem bM (fuel m : ℕ) : Nat.recOn fuel (fun _ => 1) (fun _ prev k =>
   if k ≤ 2 then 1
   else if k % 4 = 0 then prev (k / 2)
   else (k - 3) * prev ((k - 2) / 2)) m = aK fuel m := by
 induction fuel generalizing m with
 | zero=>rfl
 | succ f ih =>
  dsimp only[aK]
  split_ifs<;>simp only[ih]
private theorem bs : ∀ fuel1 fuel2 m : ℕ, m ≤ fuel1 → m ≤ fuel2 → aK fuel1 m = aK fuel2 m
 | 0, 0, _, _, _ => rfl
 | 0, _ + 1, m, o, _ => by
  have hm : m ≤ 2 := by omega
  simp only[aK,hm,↓reduceIte]
 | _ + 1,0,m,_,Y=>by
  have hm:m≤2:=by omega
  simp only[aK,hm,↓reduceIte]
 | f₁ + 1,l+1,m,o,Y=>by
  dsimp only[aK]
  by_cases hm:m≤2
  · simp only[hm,↓reduceIte]
  · simp only[hm,↓reduceIte]
    by_cases h4:m % 4=0
    · simp only[h4,↓reduceIte];exact bs f₁ l (m/2) (by omega) (by omega)
    · simp only[h4,↓reduceIte];rw[bs f₁ l ((m-2)/2) (by omega) (by omega)]
private theorem af {n : ℕ} (hn : n ≤ 2) : qbfBinBound n = 1 := by
 rw[qbfBinBound,bM]
 cases n with
 | zero=>rfl|succ m=>simp only[aK,hn,↓reduceIte]
private theorem ad {m : ℕ} (hm : 1 ≤ m) : qbfBinBound (4 * m) = qbfBinBound (2 * m) := by
 rw[qbfBinBound,bM,qbfBinBound,bM]
 obtain⟨f,hf⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:4*m≠0)
 rw[hf];have h1:¬(f+1≤2):=by omega
 have h2:(f+1) % 4=0:=by omega
 have h3:(f+1)/2=2*m:=by omega
 simp only[aK,h1,h2,h3,↓reduceIte];exact bs f (2*m) (2*m) (by omega) le_rfl
private theorem aa {m : ℕ} (hm : 1 ≤ m) :
  qbfBinBound (4 * m + 2) = (4 * m - 1) * qbfBinBound (2 * m) := by
 rw[qbfBinBound,bM (4*m+2),qbfBinBound,bM (2*m)];have h1:¬(4*m+2≤2):=by omega
 have h2:(4*m+2) % 4≠0:=by omega
 have h3:(4*m+2-2)/2=2*m:=by omega
 have h4:4*m+2-3=4*m-1:=by omega
 have hst:aK ((4*m+1)+1) (4*m+2)=(4*m+2-3)*aK (4*m+1) ((4*m+2-2)/2):=by rw[aK,if_neg h1,if_neg h2]
 change aK ((4*m+1)+1) (4*m+2) = _;rw[hst,h3,h4,bs (4*m+1) (2*m) (2*m) (by omega) le_rfl]
private theorem aV : ∀ n : ℕ, 2 ≤ n → Even n → Odd (qbfBinBound n) ∧
   ∃ M : Fin (qbfBinBound n * (n - 1)) → Perm (Fin n), IsQBF n (qbfBinBound n) M := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn he
  by_cases hn2:n=2
  · subst hn2
    rw[af le_rfl]
    obtain⟨M2,Y,_⟩:=bA
    exact⟨odd_one,M2,Y⟩
  · by_cases h4:n % 4=0
    · set m:=n/4
      have hnm:n=4*m:=by omega
      have hm1:1≤m:=by omega
      rcases ih (2*m) (by omega) (by omega) ⟨m,by omega⟩with⟨o,M0,l⟩
      rw[hnm,ad hm1]
      refine⟨o,?_⟩
      obtain⟨M2,Y,_⟩:=bA
      have hp:=bB (by omega) (by omega:2≤2*m) Y l;have heq:2*(2*m)=4*m:=by omega
      rwa[one_mul,heq]at hp
    · set m:=(n-2)/4
      have hnm:n=4*m+2:=by obtain⟨t,rfl⟩:=he;omega
      have hm1:1≤m:=by omega
      rcases ih (4*m) (by omega) (by omega) ⟨2*m,by omega⟩with⟨o,M0,l⟩
      rw[hnm,aa hm1,←ad hm1];have hodd_f:Odd (4*m-1):=⟨2*m-1,by omega⟩
      obtain⟨M',Z,_⟩:=ch (by omega:2≤4*m) l
      exact⟨hodd_f.mul o,M',Z⟩
private def aZ (prev : ℕ → ℕ) (m : ℕ) : ℕ :=
 ((Icc 2 (m - 2)).filter (fun d : ℕ => Even d ∧ d ∣ m ∧ Even (m / d))).fold
  min ((m - 3) * prev (m - 2)) (fun d : ℕ => prev d * prev (m / d))
private def a0 : ℕ → ℕ → ℕ
 | 0, _ => 1 | fuel + 1, m => if m ≤ 2 then 1 else aZ (a0 fuel) m
private theorem cF (fuel m : ℕ) : Nat.recOn fuel (fun _ => 1)
   (fun _ prev k => if k ≤ 2 then 1 else aZ prev k) m = a0 fuel m := by
 induction fuel generalizing m with
 | zero=>rfl
 | succ f ih =>
  dsimp only[a0]
  by_cases hk:m≤2
  · simp only[hk,↓reduceIte]
  · simp only[hk,↓reduceIte];exact congrArg (fun g=>aZ g m) (funext ih)
private theorem bu : ∀ f₁ l m : ℕ, m ≤ f₁ → m ≤ l → a0 f₁ m = a0 l m
 | 0, 0, _, _, _ => rfl
 | 0, _ + 1, m, o, _ => by simp only [a0, show m ≤ 2 from by omega, ↓reduceIte]
 | _ + 1, 0, m, _, Y => by simp only [a0, show m ≤ 2 from by omega, ↓reduceIte]
 | f₁ + 1, l + 1, m, o, Y => by
  dsimp only [a0]
  by_cases hm : m ≤ 2
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, aZ]
    rw [bu f₁ l (m - 2) (by omega) (by omega)];refine Finset.fold_congr fun d hd => ?_
    have hmem := (mem_filter.mp hd).1;rw [mem_Icc] at hmem
    have hq : m / d ≤ m - 2 := by have : m/d≤m/2:=Nat.div_le_div_left hmem.1 (by omega);omega
    rw[bu f₁ l d (by omega) (by omega),bu f₁ l (m/d) (by omega) (by omega)]
private theorem cn : qbfMulBound 2 = 1 := by
 change Nat.recOn 2 (fun _ => 1) (fun _ prev k=>if k≤2 then 1 else aZ prev k) 2=1;rw[cF];rfl
private theorem bE {n : ℕ} (hn : 4 ≤ n) : qbfMulBound n = aZ qbfMulBound n := by
 have hdef:qbfMulBound n=a0 n n:=cF n n;rw[hdef]
 obtain⟨f,hf⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
 rw[hf];have h1:¬(f+1≤2):=by omega
 simp only[a0,h1,↓reduceIte,aZ]
 have heq:∀k:ℕ,k≤f→a0 f k=qbfMulBound k:=fun k hk=>(bu f k k hk le_rfl).trans (cF k k).symm
 rw[heq (f+1-2) (by omega)];refine Finset.fold_congr fun d hd => ?_
 have hmem:=mem_Icc.mp (mem_filter.mp hd).1
 have hq:(f+1)/d≤f:=by have : (f+1)/d≤(f+1)/2:=Nat.div_le_div_left hmem.1 (by omega);omega
 rw[heq d (by omega),heq ((f+1)/d) hq]
private theorem cv {n : ℕ} (hn : 4 ≤ n) : qbfMulBound n ≤ (n - 3) * qbfMulBound (n - 2) := by
 rw[bE hn,aZ,Finset.fold_min_le];exact Or.inl le_rfl
private theorem bI {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hed : Even d) (heq : Even q) :
  qbfMulBound (d * q) ≤ qbfMulBound d * qbfMulBound q := by
 have hn:4≤d*q:=Nat.mul_le_mul hd hq;rw[bE hn,aZ,Finset.fold_min_le]
 refine Or.inr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,hed,dvd_mul_right d q,?_⟩,?_⟩
 · have h2d:d+2≤d*2:=by omega
   have : d*2≤d*q:=Nat.mul_le_mul_left d hq;omega
 · rwa[Nat.mul_div_cancel_left q (by omega)]
 · rw[Nat.mul_div_cancel_left q (by omega)]
private theorem dS {α : Type*} (S : Finset α) (b : ℕ) (f : α → ℕ) :
  S.fold min b f = b ∨ ∃ x ∈ S, S.fold min b f = f x := by
 classical
 induction S using Finset.induction_on with
 | empty=>exact Or.inl rfl
 | @insert a s ha ih =>
  rw[Finset.fold_insert ha]
  rcases min_choice (f a) (s.fold min b f)with h|h
  · exact Or.inr ⟨a,mem_insert_self a s,h⟩
  · rw[h];exact ih.elim Or.inl fun⟨x,hx,he⟩=>Or.inr ⟨x,mem_insert_of_mem hx,he⟩
private theorem ag : ∀ n : ℕ, 2 ≤ n → Even n → Odd (qbfMulBound n) ∧ qbfMulBound n ≤ qbfBinBound n ∧
   ∃ M : Fin (qbfMulBound n * (n - 1)) → Perm (Fin n), IsQBF n (qbfMulBound n) M := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn he
  by_cases hn2:n=2
  · subst hn2
    rw[cn,af le_rfl]
    obtain⟨M2,o,_⟩:=bA
    exact⟨odd_one,le_rfl,M2,o⟩
  · have hn4:4≤n:=by obtain⟨t,rfl⟩:=he;omega
    have hle:qbfMulBound n≤qbfBinBound n:=by
     by_cases h4:n % 4=0
     · set m:=n/4
       have hnm:n=2*(2*m):=by omega
       have hm1:1≤m:=by omega
       have hih:=(ih (2*m) (by omega) (by omega) ⟨m,by omega⟩).2.1;rw[hnm]
       calc qbfMulBound (2*(2*m))
           ≤ qbfMulBound 2*qbfMulBound (2*m):=bI le_rfl (by omega) even_two ⟨m,by omega⟩
         _ = qbfMulBound (2*m):=by rw[cn,one_mul]
         _ ≤ qbfBinBound (2*m):=hih
         _ = qbfBinBound (2*(2*m)):=by rw[show 2*(2*m)=4*m from by ring,ad hm1]
     · set m:=(n-2)/4
       have hnm:n=4*m+2:=by obtain⟨t,rfl⟩:=he;omega
       have hm1:1≤m:=by omega
       have hih:=(ih (4*m) (by omega) (by omega) ⟨2*m,by omega⟩).2.1;rw[hnm,aa hm1,←ad hm1]
       calc qbfMulBound (4*m+2)
           ≤ (4*m+2-3)*qbfMulBound (4*m+2-2):=cv (by omega)
         _ = (4*m-1)*qbfMulBound (4*m):=by
             rw[show 4*m+2-3=4*m-1 from by omega,
               show 4*m+2-2=4*m from by omega]
         _ ≤ (4*m-1)*qbfBinBound (4*m):=Nat.mul_le_mul_left _ hih
    have hex:Odd (qbfMulBound n)∧∃M : Fin (qbfMulBound n*(n-1))→Perm (Fin n),
       IsQBF n (qbfMulBound n) M:=by
     have hst:=bE hn4;dsimp only[aZ]at hst
     rcases dS
      ((Icc 2 (n-2)).filter (fun d=>Even d∧d∣n∧Even (n/d)))
      ((n-3)*qbfMulBound (n-2))
      (fun d=>qbfMulBound d*qbfMulBound (n/d))with ha|⟨d,hd,hfd⟩
     · have heq:qbfMulBound n=(n-3)*qbfMulBound (n-2):=hst.trans ha
       have hen2:Even (n-2):=by obtain⟨t,rfl⟩:=he;exact⟨t-1,by omega⟩
       rcases ih (n-2) (by omega) (by omega) hen2 with⟨e7,_,M0,l⟩
       have hod3:Odd (n-3):=by obtain⟨t,rfl⟩:=he;exact⟨t-2,by omega⟩
       obtain⟨M',e9,_⟩:=ch (by omega:2≤n-2) l
       have hsub:n-2-1=n-3:=by omega
       have hadd:n-2+2=n:=by omega
       rw[heq]
       refine⟨hod3.mul e7,?_⟩
       have hex':∃M : Fin (((n-2-1)*qbfMulBound (n-2))*(n-2+2-1))→Perm (Fin (n-2+2)),
        IsQBF (n-2+2) ((n-2-1)*qbfMulBound (n-2)) M:=⟨M',e9⟩
       rwa[hsub,hadd]at hex'
     · have heq:qbfMulBound n=qbfMulBound d*qbfMulBound (n/d):=hst.trans hfd
       rcases mem_filter.mp hd with⟨hI,hed,d9,heq'⟩
       rcases mem_Icc.mp hI with⟨e6,ee⟩
       have hmul:d*(n/d)=n:=Nat.mul_div_cancel' d9
       have hq2:2≤n/d:=by
        by_contra hlt
        have : n/d≤1:=by omega
        have : d*(n/d)≤d*1:=Nat.mul_le_mul_left d this;omega
       have hqlt:n/d<n:=Nat.div_lt_self (by omega) (by omega)
       rcases ih d (by omega) e6 hed with⟨Z,_,M1,e8⟩
       rcases ih (n/d) hqlt hq2 heq' with⟨Y,_,M2,o⟩
       rw[heq]
       refine⟨Z.mul Y,?_⟩
       have hp:=bB e6 hq2 e8 o;rwa[hmul]at hp
    exact⟨hex.1,hle,hex.2⟩
private theorem aC {n : ℕ} (hn : 2 ≤ n) (he : Even n) : 1 ≤ minOddURS n ∧ Odd (minOddURS n) ∧
   (∃ A : Fin (minOddURS n * n) → Fin n → Fin n, IsURS n (minOddURS n) A) ∧
   minOddURS n ≤ qbfMulBound n ∧
   (∀ k : ℕ, Odd k → ((∃ A : Fin (k * n) → Fin n → Fin n, IsURS n k A) ↔ minOddURS n ≤ k)) := by
 let S:Set ℕ:={k:ℕ|0<k∧Odd k∧∃A : Fin (k*n)→Fin n→Fin n,IsURS n k A}
 rcases ag n hn he with⟨Z,_,M,hM⟩
 have hpos:0<qbfMulBound n:=Odd.pos Z;have hmem:qbfMulBound n∈S:=⟨hpos,Z,ac M,(aL hn M hM.1).mp hM⟩
 have hsInf:minOddURS n∈S:=Nat.sInf_mem ⟨qbfMulBound n,hmem⟩
 rcases hsInf with⟨Y,o,hA⟩
 refine⟨Y,o,hA,Nat.sInf_le hmem,fun k hk => ?_⟩
 constructor
 · intro e6;exact Nat.sInf_le ⟨Odd.pos hk,hk,e6⟩
 · intro d9
   have hev:Even (k-minOddURS n):=by
    rcases hk with⟨a,rfl⟩;rcases o with⟨b,hb⟩
    rw[hb];exact⟨a-b,by omega⟩
   obtain⟨A0,e8⟩:=hA
   obtain⟨l,e7⟩:=cZ (by omega:1≤n) hev
   have hst:∃A,IsURS n (minOddURS n+(k-minOddURS n)) A:=⟨aw A0 l,bU e8 e7⟩
   rwa[Nat.add_sub_of_le d9]at hst
private theorem br : ∀ n : ℕ, 2 ≤ n → Even n →
  qbfBinBound n ≤ 2 ^ ((Nat.log 2 n + 2).choose 2 - 3) := by
 have hch:∀L:ℕ,1≤L→((L+1+2).choose 2-3)=((L+2).choose 2-3)+(L+2):=by
  intro L hL
  have hc:(L+3).choose 2=(L+2).choose 2+(L+2):=by
   rw[show L+3=(L+2)+1 from rfl,Nat.choose_succ_succ (L+2) 1,Nat.choose_one_right,add_comm]
  have hge:3≤(L+2).choose 2:=by
   calc 3=(3).choose 2:=rfl
     _ ≤ (L+2).choose 2:=Nat.choose_le_choose 2 (by omega)
  rw[show L+1+2=L+3 from by omega,hc];omega
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn he
  by_cases hn2:n=2
  · subst hn2;rw[af le_rfl];exact Nat.one_le_two_pow
  · by_cases h4:n % 4=0
    · set m:=n/4
      have hnm:n=2*(2*m):=by omega
      have hm1:1≤m:=by omega
      have hlog:Nat.log 2 (2*(2*m))=Nat.log 2 (2*m)+1:=by
       have hd:2*(2*m)/2=2*m:=by omega
       rw[Nat.log_of_one_lt_of_le (by omega) (by omega),hd]
      rw[show n=4*m from by omega,ad hm1,
       show 4*m=2*(2*m)from by omega,hlog]
      exact(ih (2*m) (by omega) (by omega) ⟨m,by omega⟩).trans
        (Nat.pow_le_pow_right (by omega)
          (Nat.sub_le_sub_right (Nat.choose_le_choose 2 (by omega)) 3))
    · set m:=(n-2)/4
      have hnm:n=4*m+2:=by obtain⟨t,rfl⟩:=he;omega
      have hm1:1≤m:=by omega
      have hlog:Nat.log 2 (4*m+2)=Nat.log 2 (2*m)+1:=by
       have hd:(4*m+2)/2=2*m+1:=by omega
       have h1:Nat.log 2 (4*m+2)=Nat.log 2 (2*m+1)+1:=by
        rw[←hd];exact Nat.log_of_one_lt_of_le (by omega) (by omega)
       have h2:Nat.log 2 (2*m+1)=Nat.log 2 (2*m):=by
        apply le_antisymm
        · refine Nat.le_of_not_lt fun l => ?_
          have hle1:Nat.log 2 (2*m)+1≤Nat.log 2 (2*m+1):=l
          have hp1:2^(Nat.log 2 (2*m)+1)≤2*m+1:=(Nat.pow_le_pow_right (by omega) hle1).trans
              (Nat.pow_log_le_self 2 (by omega))
          have hp2:2*m<2^(Nat.log 2 (2*m)+1):=Nat.lt_pow_succ_log_self (by omega) (2*m)
          have hev:Even (2^(Nat.log 2 (2*m)+1)):=⟨2^Nat.log 2 (2*m),by rw[pow_succ];ring⟩
          rcases hev with⟨u,hu⟩;omega
        · exact Nat.log_mono_right (by omega)
       rw[h1,h2]
      set L:=Nat.log 2 (2*m);have hL1:1≤L:=Nat.le_log_of_pow_le (by omega) (by omega)
      have h2m_lt:2*m<2^(L+1):=Nat.lt_pow_succ_log_self (by omega) (2*m)
      have hfac:4*m-1≤2^(L+2):=by
       have : 2^(L+2)=2*2^(L+1):=by rw[pow_succ];ring
       omega
      rw[hnm,aa hm1,hlog,hch L hL1,pow_add,mul_comm (2 ^ _)]
      exact Nat.mul_le_mul hfac (ih (2*m) (by omega) (by omega) ⟨m,by omega⟩)
private theorem aD : ∀ n : ℕ, 2 ≤ n → Even n → qbfBinBound n < 2 ^ (n / 2) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn he
  by_cases hsmall:n≤22
  · obtain⟨k,rfl⟩:=he
    have hk1:1≤k:=by omega
    have hk11:k≤11:=by omega
    rcases(by omega:k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11) with
     rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw[af le_rfl];norm_num
    · rw[show 2+2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 3+3=4*1+2 from rfl,aa le_rfl,af le_rfl];norm_num
    · rw[show 4+4=4*2 from rfl,ad (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 5+5=4*2+2 from rfl,aa (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 6+6=4*3 from rfl,ad (by omega),
        show 2*3=4*1+2 from rfl,aa le_rfl,af le_rfl];norm_num
    · rw[show 7+7=4*3+2 from rfl,aa (by omega),
        show 2*3=4*1+2 from rfl,aa le_rfl,af le_rfl];norm_num
    · rw[show 8+8=4*4 from rfl,ad (by omega),
        show 2*4=4*2 from rfl,ad (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 9+9=4*4+2 from rfl,aa (by omega),
        show 2*4=4*2 from rfl,ad (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 10+10=4*5 from rfl,ad (by omega),
        show 2*5=4*2+2 from rfl,aa (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
    · rw[show 11+11=4*5+2 from rfl,aa (by omega),
        show 2*5=4*2+2 from rfl,aa (by omega),
        show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
  · by_cases h4:n % 4=0
    · set m:=n/4
      have hnm:n=4*m:=by omega
      have hm1:1≤m:=by omega
      rw[hnm,ad hm1]
      exact(ih (2*m) (by omega) (by omega) ⟨m,by omega⟩).trans
        (Nat.pow_lt_pow_right (by omega) (by omega))
    · set m:=(n-2)/4
      have hnm:n=4*m+2:=by obtain⟨t,rfl⟩:=he;omega
      have hm6:6≤m:=by omega
      have h2m:4*m-1≤2^(m+1):=by
       obtain⟨t,ht⟩:=Nat.exists_eq_add_of_le hm6
       rw[ht];clear ht
       induction t with
       | zero=>norm_num
       | succ t iht =>
        have hp:2^(6+(t+1)+1)=2*2^(6+t+1):=by
         rw[show 6+(t+1)+1=(6+t+1)+1 from by omega,pow_succ];ring
        have h4:4≤2^(6+t+1) :=
         le_trans (by norm_num:4≤2^2) (Nat.pow_le_pow_right (by omega) (by omega))
        exact le_trans (by omega:4*(6+(t+1))-1≤(4*(6+t)-1)+4)
          (le_trans (Nat.add_le_add iht h4) (by rw[hp,two_mul]))
      rw[hnm,aa (by omega),
        show(4*m+2)/2=(m+1)+m from by omega,pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h2m) (Nat.mul_lt_mul_of_pos_left
       (by simpa only[show 2*m/2=m from by omega] using ih (2*m) (by omega) (by omega) ⟨m,by omega⟩)
       (Nat.two_pow_pos (m+1)))
private def cR : ℕ → ℕ → ℕ
 | 0, _ => 0 | f + 1, m => if m = 0 then 0 else m % 2 + cR f (m / 2)
private theorem dO (f m : ℕ) : Nat.recOn f (fun _ => 0)
  (fun _ prev k => if k = 0 then 0 else k % 2 + prev (k / 2)) m = cR f m := by
 induction f generalizing m with
 | zero=>rfl|succ f ih=>dsimp only[cR];split_ifs<;>simp only[ih]
private theorem dh : ∀ f₁ l m : ℕ, m ≤ f₁ → m ≤ l → cR f₁ m = cR l m
 | 0, 0, _, _, _ => rfl
 | 0, _ + 1, m, o, _ => by simp only [cR, show m = 0 from by omega, ↓reduceIte]
 | _ + 1, 0, m, _, Y => by simp only [cR, show m = 0 from by omega, ↓reduceIte]
 | f₁ + 1, l + 1, m, o, Y => by
  dsimp only [cR]
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, dh f₁ l (m / 2) (by omega) (by omega)]
private theorem aW {n : ℕ} (hn : 1 ≤ n) : binaryWeight n = n % 2 + binaryWeight (n / 2) := by
 rw[binaryWeight,dO,binaryWeight,dO]
 obtain⟨f,hf⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
 rw[hf];dsimp only[cR];rw[if_neg (by omega),dh f ((f+1)/2) ((f+1)/2) (by omega) le_rfl]
private theorem du {n : ℕ} (hn : 1 ≤ n) : 1 ≤ binaryWeight n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  rw[aW hn]
  by_cases h1:n=1
  · subst h1;omega
  · have:=ih (n/2) (by omega) (by omega);omega
private theorem c8 : ∀ a : ℕ, binaryWeight (2 ^ a) = 1
 | 0 => rfl
 | a + 1 => by
  have hp : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  rw [aW hp, pow_succ, Nat.mul_mod_left, zero_add,Nat.mul_div_cancel _ (by omega), c8 a]
private theorem c9 : ∀ n : ℕ, 4 ≤ n → Even n → qbfBinBound n ≤ (n - 3) ^ (binaryWeight n - 1) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn he
  by_cases h4:n % 4=0
  · set m:=n/4
    have hnm:n=4*m:=by omega
    have hm1:1≤m:=by omega
    have hbw:binaryWeight (4*m)=binaryWeight (2*m):=by
     rw[aW (by omega),show 4*m % 2=0 from by omega,zero_add,
       show 4*m/2=2*m from by omega]
    rw[hnm,ad hm1,hbw]
    by_cases hm2:m=1
    · rw[hm2,af le_rfl];exact Nat.one_le_pow _ _ (by omega)
    · exact(ih (2*m) (by omega) (by omega) ⟨m,by omega⟩).trans
        (Nat.pow_le_pow_left (by omega) _)
  · set m:=(n-2)/4
    have hnm:n=4*m+2:=by obtain⟨t,rfl⟩:=he;omega
    have hm1:1≤m:=by omega
    have hbw:binaryWeight (4*m+2)=1+binaryWeight (2*m):=by
     rw[aW (by omega),show(4*m+2) % 2=0 from by omega,zero_add,
       show(4*m+2)/2=2*m+1 from by omega,aW (by omega),
       show(2*m+1) % 2=1 from by omega,show(2*m+1)/2=m from by omega,
       aW (by omega:1≤2*m),show 2*m % 2=0 from by omega,zero_add,
       show 2*m/2=m from by omega]
    have hpos:1≤binaryWeight (2*m):=du (by omega)
    rw[hnm,aa hm1,hbw,show 1+binaryWeight (2*m)-1=(binaryWeight (2*m)-1)+1 from by omega,
     pow_succ,mul_comm ((4*m+2-3) ^ _),show 4*m+2-3=4*m-1 from by omega]
    refine Nat.mul_le_mul_left _ ?_
    by_cases hm2:m=1
    · rw[hm2,af le_rfl];exact Nat.one_le_pow _ _ (by omega)
    · exact(ih (2*m) (by omega) (by omega) ⟨m,by omega⟩).trans
        (Nat.pow_le_pow_left (by omega) _)
private theorem aX : ∀ a : ℕ, 1 ≤ a → qbfBinBound (2 ^ a) = 1
 | 0, h => by omega
 | 1, _ => af le_rfl
 | a + 2, _ => by
  have heq : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
  have heq2:2*2^a=2^(a+1):=by ring
  rw[heq,ad Nat.one_le_two_pow,heq2,aX (a+1) (by omega)]
private theorem ci (a b : ℕ) (hb : 1 ≤ b) (l : b < a) :
  qbfBinBound (2 ^ a + 2 ^ b) = 2 ^ (a - b + 1) - 1 := by
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hb
 induction t generalizing a with
 | zero =>
  obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤a from by omega)
  have heq:2^(2+d)+2^(1+0)=4*2^d+2:=by ring
  have h2:2*2^d=2^(d+1):=by ring
  have h3:4*2^d=2^(2+d-(1+0)+1):=by rw[show 2+d-(1+0)+1=d+2 from by omega];ring
  rw[heq,aa Nat.one_le_two_pow,h2,aX (d+1) (by omega),mul_one,h3]
 | succ t ih =>
  obtain⟨a',rfl⟩:=Nat.exists_eq_add_of_le (show 1≤a from by omega)
  have hlt:1+t<a':=by omega
  have ha1:1≤a':=by omega
  obtain⟨u,rfl⟩:=Nat.exists_eq_add_of_le ha1
  have heq:2^(1+(1+u))+2^(1+(t+1))=4*(2^u+2^t):=by ring
  have heq2:2*(2^u+2^t)=2^(1+u)+2^(1+t):=by ring
  have hsub:1+(1+u)-(1+(t+1))=1+u-(1+t):=by omega
  have hpos:1≤2^u+2^t:=le_trans Nat.one_le_two_pow (Nat.le_add_left _ _);have h1t:1≤1+t:=by omega
  rw[heq,ad hpos,heq2,ih (1+u) h1t hlt,hsub]
private theorem bb {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
  ∀ s : ℕ, qbfBinBound (n * 2 ^ s) = qbfBinBound n
 | 0 => by rw [pow_zero, mul_one]
 | s + 1 => by
  obtain ⟨k, rfl⟩ := he;have hk : 1 ≤ k := by omega
  have heq:(k+k)*2^(s+1)=4*(k*2^s):=by ring
  have heq2:2*(k*2^s)=(k+k)*2^s:=by ring
  rw[heq,ad (Nat.mul_le_mul hk Nat.one_le_two_pow),heq2,bb hn ⟨k,rfl⟩ s]
private theorem bc {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
  ∀ s : ℕ, qbfMulBound (n * 2 ^ s) ≤ qbfMulBound n
 | 0 => by rw [pow_zero, mul_one]
 | s + 1 => by
  have heq : n * 2 ^ (s + 1) = 2 * (n * 2 ^ s) := by ring
  have h2:2≤n*2^s:=by
   calc 2≤n*1:=by omega
     _ ≤ n*2^s:=Nat.mul_le_mul_left n Nat.one_le_two_pow
  have hes:Even (n*2^s):=he.mul_right _;rw[heq]
  calc qbfMulBound (2*(n*2^s))
      ≤ qbfMulBound 2*qbfMulBound (n*2^s):=bI le_rfl h2 even_two hes
    _ = qbfMulBound (n*2^s):=by rw[cn,one_mul]
    _ ≤ qbfMulBound n:=bc hn he s
private theorem dG : qbfMulBound 60 ≤ 21 ∧ qbfBinBound 60 = 891 ∧
   qbfMulBound 62 ≤ 1239 ∧ qbfBinBound 62 = 52569 := by
 have hb6:qbfBinBound 6=3:=by rw[show(6:ℕ)=4*1+2 from rfl,aa le_rfl,af le_rfl]
 have hb10:qbfBinBound 10=7:=by rw[show(10:ℕ)=2^3+2^1 from rfl,ci 3 1 le_rfl (by omega)];norm_num
 have hb14:qbfBinBound 14=33:=by
  rw[show(14:ℕ)=4*3+2 from rfl,aa (by omega),
    show 2*3=6 from rfl,hb6]
 have hb30:qbfBinBound 30=891:=by
  rw[show(30:ℕ)=4*7+2 from rfl,aa (by omega),
    show 2*7=14 from rfl,hb14]
 have hb60:qbfBinBound 60=891:=by
  rw[show(60:ℕ)=4*15 from rfl,ad (by omega),
    show 2*15=30 from rfl,hb30]
 have hb62:qbfBinBound 62=52569:=by
  rw[show(62:ℕ)=4*15+2 from rfl,aa (by omega),
    show 2*15=30 from rfl,hb30]
 have hm6:qbfMulBound 6≤3:=(ag 6 (by omega) ⟨3,rfl⟩).2.1.trans_eq hb6
 have hm10:qbfMulBound 10≤7:=(ag 10 (by omega) ⟨5,rfl⟩).2.1.trans_eq hb10
 have hm60:qbfMulBound 60≤21:=by
  calc qbfMulBound 60=qbfMulBound (6*10):=rfl
    _ ≤ qbfMulBound 6*qbfMulBound 10:=bI (by omega) (by omega) ⟨3,rfl⟩ ⟨5,rfl⟩
    _ ≤ 3*7:=Nat.mul_le_mul hm6 hm10
    _ = 21:=rfl
 have hm62:qbfMulBound 62≤1239:=by
  calc qbfMulBound 62≤(62-3)*qbfMulBound (62-2):=cv (by omega)
    _ = 59*qbfMulBound 60:=by norm_num
    _ ≤ 59*21:=Nat.mul_le_mul_left 59 hm60
    _ = 1239:=by norm_num
 exact⟨hm60,hb60,hm62,hb62⟩
end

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
  refine⟨⟨af le_rfl,fun m hm=>ad hm,fun m hm=>aa hm⟩,?_,?_,?_⟩
  · intro n hn he
    rcases aC hn he with⟨h1,ho1,hA,hle1,hup⟩
    rcases ag n hn he with⟨ho2,hle2,_⟩
    rcases aV n hn he with⟨ho3,_⟩
    exact⟨h1,ho1,ho2,ho3,hA,hup,hle1,hle2,br n hn he,aD n hn he,fun hn4=>c9 n hn4 he⟩
  · intro a b hb hba
    have heq:=ci a b hb hba
    have hev:Even (2^a+2^b):=by
      have ep:∀c:ℕ,1≤c→Even (2^c):=fun c hc=>by
        obtain⟨u,rfl⟩:=Nat.exists_eq_add_of_le hc;exact⟨2^u,by ring⟩
      exact(ep a (by omega)).add (ep b hb)
    have h2:2≤2^a+2^b:=by have:=Nat.one_le_two_pow (n:=a);have:=Nat.one_le_two_pow (n:=b);omega
    refine⟨heq,?_⟩
    exact((aC h2 hev).2.2.2.1.trans (ag _ h2 hev).2.1).trans_eq heq
  · intro s
    rcases dG with⟨hm60,hb60,hm62,hb62⟩
    have h60e:Even (60*2^s):=Even.mul_right ⟨30,rfl⟩ _
    have h62e:Even (62*2^s):=Even.mul_right ⟨31,rfl⟩ _
    have h60p:2≤60*2^s:=by have:=Nat.one_le_two_pow (n:=s);omega
    have h62p:2≤62*2^s:=by have:=Nat.one_le_two_pow (n:=s);omega
    exact⟨(aC h60p h60e).2.2.2.1,(bc (by omega) ⟨30,rfl⟩ s).trans hm60,
      (bb (by omega) ⟨30,rfl⟩ s).trans hb60,
      (aC h62p h62e).2.2.2.1,
      (bc (by omega) ⟨31,rfl⟩ s).trans hm62,
      (bb (by omega) ⟨31,rfl⟩ s).trans hb62⟩
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem a5 (Z : ℝ) (o : 0 < Z) : Tendsto
   (fun m : ℕ => Real.log (qbfBinBound (2 * (m + 1)) : ℝ) / ((2 * (m + 1) : ℝ) ^ Z))
   atTop (nhds 0) := by
 let Y:ℝ:=Z/3;have l:0<Y:=by dsimp only[Y];linarith only[o]
 have hlog2:0<Real.log 2:=log_pos (by norm_num);let K:ℝ:=(1/(Y*Real.log 2)+2)^2*Real.log 2
 have hbound:∀m:ℕ,0≤Real.log (qbfBinBound (2*(m+1)):ℝ)/((2*(m+1):ℝ)^Z) ∧
   Real.log (qbfBinBound (2*(m+1)):ℝ)/((2*(m+1):ℝ)^Z)≤K*((2*(m+1):ℝ)^(-Y)):=by
  intro m
  set n:ℕ:=2*(m+1)
  have hn2:2≤n:=by dsimp only[n];omega
  have hev:Even n:=⟨m+1,by dsimp only[n];omega⟩
  have hxn:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (show 1≤n from by omega)
  have hxp:(0:ℝ)<(n:ℝ):=by linarith only[hxn]
  have hrp:0<(n:ℝ)^Z:=rpow_pos_of_pos hxp Z
  have hnR:(2*((m:ℝ)+1))=(n:ℝ):=by dsimp only[n];push_cast;ring
  rw[hnR]
  have hq1:(1:ℝ)≤(qbfBinBound n:ℝ):=by
   exact_mod_cast (show 1≤qbfBinBound n from Odd.pos (aV n hn2 hev).1)
  refine⟨div_nonneg (log_nonneg hq1) (le_of_lt hrp),?_⟩
  set L:ℕ:=Nat.log 2 n
  have hqp:qbfBinBound n≤2^((L+2)^2):=by
   refine(br n hn2 hev).trans (Nat.pow_le_pow_right (by omega) ?_)
   refine(Nat.sub_le _ 3).trans ?_
   rw[Nat.choose_two_right,sq]
   exact(Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (by omega))
  have hlogq:Real.log (qbfBinBound n:ℝ)≤((L+2:ℝ)^2)*Real.log 2:=by
   have hcast:(qbfBinBound n:ℝ)≤(2:ℝ)^((L+2)^2):=by exact_mod_cast hqp
   have h1:=log_le_log (by linarith only[hq1]) hcast;rw[Real.log_pow]at h1
   simpa only[Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using h1
  have hL_le:(L:ℝ)≤(n:ℝ)^Y/(Y*Real.log 2):=by
   have hpow:(2:ℝ)^L≤(n:ℝ):=by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
   have hl1:(L:ℝ)*Real.log 2≤Real.log (n:ℝ):=by
    rw[←Real.log_pow];exact log_le_log (by exact pow_pos (by norm_num) L) hpow
   have hl2:Y*Real.log (n:ℝ)≤(n:ℝ)^Y:=by
    rw[←log_rpow hxp]
    have:=Real.log_le_sub_one_of_pos (rpow_pos_of_pos hxp Y)
    linarith only[this]
   rw[le_div_iff₀ (mul_pos l hlog2)]
   calc (L:ℝ)*(Y*Real.log 2)=Y*((L:ℝ)*Real.log 2):=by ring
     _ ≤ Y*Real.log (n:ℝ):=mul_le_mul_of_nonneg_left hl1 (le_of_lt l)
     _ ≤ (n:ℝ)^Y:=hl2
  have hr1:(1:ℝ)≤(n:ℝ)^Y:=Real.one_le_rpow hxn (le_of_lt l)
  have hL2:(L:ℝ)+2≤(1/(Y*Real.log 2)+2)*(n:ℝ)^Y:=by
   calc (L:ℝ)+2≤(n:ℝ)^Y/(Y*Real.log 2)+2*(n:ℝ)^Y:=by
         linarith only[hL_le,hr1]
     _ = (1/(Y*Real.log 2)+2)*(n:ℝ)^Y:=by ring
  have hposL:0≤(L:ℝ)+2:=by have : (0:ℝ)≤(L:ℝ):=Nat.cast_nonneg L;linarith only[this]
  have hsq:((L:ℝ)+2)^2≤(1/(Y*Real.log 2)+2)^2*((n:ℝ)^Y)^2:=by
   calc ((L:ℝ)+2)^2≤((1/(Y*Real.log 2)+2)*(n:ℝ)^Y)^2:=pow_le_pow_left₀ hposL hL2 2
     _ = (1/(Y*Real.log 2)+2)^2*((n:ℝ)^Y)^2:=by ring
  have hnum:Real.log (qbfBinBound n:ℝ)≤K*(n:ℝ)^(2*Y):=by
   have hr2:((n:ℝ)^Y)^2=(n:ℝ)^(2*Y):=by
    rw[←rpow_natCast ((n:ℝ)^Y) 2,←rpow_mul (le_of_lt hxp)]
    congr 1;push_cast;ring
   calc Real.log (qbfBinBound n:ℝ)≤((L:ℝ)+2)^2*Real.log 2:=by
         simpa only using hlogq
     _ ≤ ((1/(Y*Real.log 2)+2)^2*((n:ℝ)^Y)^2)*Real.log 2 :=
         mul_le_mul_of_nonneg_right hsq (le_of_lt hlog2)
     _ = K*((n:ℝ)^Y)^2:=by dsimp only[K];ring
     _ = K*(n:ℝ)^(2*Y):=by rw[hr2]
  have hreq:(n:ℝ)^(2*Y)/(n:ℝ)^Z=(n:ℝ)^(-Y):=by rw[←Real.rpow_sub hxp];congr 1;dsimp only[Y];ring
  calc Real.log (qbfBinBound n:ℝ)/(n:ℝ)^Z
      ≤ (K*(n:ℝ)^(2*Y))/(n:ℝ)^Z:=div_le_div_of_nonneg_right hnum (le_of_lt hrp)
    _ = K*((n:ℝ)^(2*Y)/(n:ℝ)^Z):=mul_div_assoc K _ _
    _ = K*(n:ℝ)^(-Y):=by rw[hreq]
 have htend_n:Tendsto (fun m:ℕ=>(2*(m+1):ℝ)) atTop atTop:=by
  refine Filter.tendsto_atTop.mpr fun B => ?_
  obtain⟨M,hM⟩:=exists_nat_ge B
  refine eventually_atTop.mpr ⟨M,fun m hm => ?_⟩
  have hm':(M:ℝ)≤(m:ℝ):=Nat.cast_le.mpr hm;linarith only[hM,hm']
 have htend_u:Tendsto (fun m:ℕ=>K*((2*(m+1):ℝ)^(-Y))) atTop (nhds 0):=by
  rw[show(0:ℝ)=K*0 from(mul_zero K).symm]
  have hinv:(fun m:ℕ=>K*((2*(m+1):ℝ)^(-Y))) = fun m:ℕ=>K*(((2*(m+1):ℝ)^Y)⁻¹):=funext fun m=>by
   rw[Real.rpow_neg (by have : (0:ℝ)≤(m:ℝ):=Nat.cast_nonneg m;linarith only[this])]
  rw[hinv]
  have hrpow_top:Tendsto (fun x:ℝ=>x^Y) atTop atTop:=by
   refine Filter.tendsto_atTop.mpr fun B => ?_
   let M:ℝ:=(max B 1)^(1/Y);have hB1:(1:ℝ)≤max B 1:=le_max_right B 1
   have hM0:0≤M:=rpow_nonneg (by linarith only[hB1]) _
   refine eventually_atTop.mpr ⟨M,fun x hx=>le_trans (le_max_left B 1) ?_⟩
   calc max B 1=(max B 1)^(1:ℝ):=(rpow_one _).symm
     _ = M^Y:=by dsimp only[M];rw[←rpow_mul (by linarith only[hB1]),one_div_mul_cancel (ne_of_gt l)]
     _ ≤ x^Y:=rpow_le_rpow hM0 hx (le_of_lt l)
  exact((hrpow_top.comp htend_n).inv_tendsto_atTop).const_mul K
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_u
  (fun m=>(hbound m).1) (fun m=>(hbound m).2)
end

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
  have hstr:∀ε : ℝ,0 < ε → Filter.Tendsto
        (fun m:ℕ=>Real.log (minOddURS (2*(m+1)):ℝ)/((2*(m+1):ℝ) ^ ε))
        Filter.atTop (nhds 0):=by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (a5 ε hε) (fun m => ?_) (fun m => ?_)
    · have h1:(1:ℝ)≤(minOddURS (2*(m+1)):ℝ):=by
        exact_mod_cast (aC (by omega) ⟨m+1,by omega⟩).1
      have hp:(0:ℝ)<(2*(m+1):ℝ):=by exact_mod_cast (show 0<2*(m+1)from by omega)
      exact div_nonneg (Real.log_nonneg h1) (le_of_lt (Real.rpow_pos_of_pos hp ε))
    · rcases aC (by omega:2≤2*(m+1)) ⟨m+1,by omega⟩ with
        ⟨h1,_,_,hle1,_⟩
      have hle2:=(ag (2*(m+1)) (by omega) ⟨m+1,by omega⟩).2.1
      have hp:(0:ℝ)<(2*(m+1):ℝ):=by exact_mod_cast (show 0<2*(m+1)from by omega)
      have hm_pos:(0:ℝ)<(minOddURS (2*(m+1)):ℝ):=by exact_mod_cast h1
      have hle:(minOddURS (2*(m+1)):ℝ)≤(qbfBinBound (2*(m+1)):ℝ):=by exact_mod_cast hle1.trans hle2
      exact div_le_div_of_nonneg_right (Real.log_le_log hm_pos hle)
        (le_of_lt (Real.rpow_pos_of_pos hp ε))
  refine⟨fun C hC => ?_,hstr⟩
  have hlogC:0<Real.log C:=Real.log_pos hC;have hev:=(hstr 1 one_pos).eventually (gt_mem_nhds hlogC)
  rw[Filter.eventually_atTop]at hev
  obtain⟨M,hM⟩:=hev
  refine⟨2*(M+1),fun n hn he => ?_⟩
  obtain⟨t,rfl⟩:=he
  have ht1:1≤t:=by omega
  set m:ℕ:=t-1
  have hnm:t+t=2*(m+1):=by omega
  rw[hnm];have hmM:M≤m:=by omega
  have hlt:Real.log (minOddURS (2*(m+1)):ℝ)/((2*(m+1):ℝ)^(1:ℝ))<Real.log C:=hM m hmM
  rw[Real.rpow_one]at hlt
  have hnp:(0:ℝ)<(2*(m+1):ℝ):=by exact_mod_cast (show 0<2*(m+1)from by omega)
  have hlog_le:Real.log (minOddURS (2*(m+1)):ℝ)≤Real.log (C^(2*(m+1))):=by
    rw[Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    have:=(div_lt_iff₀ hnp).mp hlt
    linarith only[this]
  have hm_pos:(0:ℝ)<(minOddURS (2*(m+1)):ℝ):=by exact_mod_cast (aC (by omega) ⟨m+1,by omega⟩).1
  have hCp:0<C^(2*(m+1)):=pow_pos (by linarith only[hC]) _
  exact(Real.log_le_log_iff hm_pos hCp).mp hlog_le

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
  refine⟨2,by norm_num,fun n hn he => ?_⟩
  rcases aC hn he with⟨_,hod,hA,hle1,_⟩
  have hle2:=(ag n hn he).2.1;have hlt:=aD n hn he
  have hpow:2^(n/2)≤2^n:=Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 2)
  have hnat:minOddURS n≤2^n:=le_of_lt ((lt_of_le_of_lt (hle1.trans hle2) hlt).trans_le hpow)
  refine⟨hod,hA,?_⟩
  exact_mod_cast hnat
/-! ### Pillar II: Projective `PSL_2(F_q)` Quadratic Bound and Group-Induced Simple URS -/
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem aH {n : ℕ} (G : Subgroup (Perm (Fin n)))
  [DecidablePred (· ∈ G)] (e8 : IsGenerouslyTransitive G) :
  IsSetURS (univ.filter (fun g : Perm (Fin n) => g ∈ G)) := by
 intro j1 j2 _ p q;let S:Finset (Perm (Fin n)):=univ.filter (fun g=>g∈G)
 have hmemS:∀g:Perm (Fin n),g∈S↔g∈G:=fun g=>by simp only[S,mem_filter,mem_univ,true_and]
 by_cases hpq:p=q
 · subst hpq;rfl
 · obtain⟨s,hs,e7,e6⟩:=e8.2 p q hpq
   refine card_bij (fun g _ => s*g) ?_ ?_ ?_
   · intro g hg
     rcases mem_filter.mp hg with⟨d9,Y,Z⟩
     refine mem_filter.mpr ⟨(hmemS _).mpr (G.mul_mem hs ((hmemS g).mp d9)),?_,?_⟩
     · simp only[Perm.coe_mul,comp_apply,Y,e7]
     · simp only[Perm.coe_mul,comp_apply,Z,e6]
   · intro l _ o _ h;exact mul_left_cancel h
   · intro g hg
     rcases mem_filter.mp hg with⟨d9,Y,Z⟩
     refine⟨s⁻¹ * g,mem_filter.mpr
      ⟨(hmemS _).mpr (G.mul_mem (G.inv_mem hs) ((hmemS g).mp d9)),?_,?_⟩,
      mul_inv_cancel_left s g⟩
     · change s.symm (g j1)=p;rw[Y,←e7];exact s.symm_apply_apply p
     · change s.symm (g j2)=q;rw[Z,←e6];exact s.symm_apply_apply q
private theorem ar {n k : ℕ} (hn : 2 ≤ n) {S : Finset (Perm (Fin n))}
  (Y : S.card = k * n) (hS : IsSetURS S) :
  ∃ A : Fin (k * n) → Fin n → Fin n, IsSimpleURS n k A := by
 have heq:Nonempty (Fin (k*n)≃{g:Perm (Fin n) // g∈S}) :=
  ⟨Fintype.equivOfCardEq (by rw[Fintype.card_fin,Fintype.card_coe,Y])⟩
 obtain⟨e⟩:=heq
 let A:Fin (k*n)→Fin n→Fin n:=fun i j=>(e i).1 j
 have hbiv:∀j1 j2 p q:Fin n,bivariateFreq A j1 j2 p q=(S.filter (fun g=>g j1=p∧g j2=q)).card:=by
  intro j1 j2 p q;simp only[bivariateFreq];refine card_bij (fun i _ => (e i).1) ?_ ?_ ?_
  · intro i hi;exact mem_filter.mpr ⟨(e i).2,(mem_filter.mp hi).2⟩
  · intro l _ o _ h;exact e.injective (Subtype.ext h)
  · intro g hg
    rcases mem_filter.mp hg with⟨d9,hp⟩
    refine⟨e.symm ⟨g,d9⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · dsimp only[A];rw[e.apply_symm_apply];exact hp
    · rw[e.apply_symm_apply]
 have hbij:∀i,Bijective (A i):=fun i=>(e i).1.bijective
 have hsym:∀j1 j2,j1≠j2→∀p q,
   bivariateFreq A j1 j2 p q=bivariateFreq A j1 j2 q p:=fun j1 j2 Z p q=>by
  rw[hbiv,hbiv];exact hS j1 j2 Z p q
 refine⟨A,⟨hbij,b9 hn A hbij hsym,hsym⟩,fun l o h => ?_⟩
 exact e.injective (Subtype.ext (Equiv.ext (congrFun h)))
private theorem aM {n k : ℕ} (hn : 2 ≤ n) (G : Subgroup (Perm (Fin n))) (l : Nat.card G = k * n)
  (o : IsGenerouslyTransitive G) :
  ∃ A : Fin (k * n) → Fin n → Fin n, IsSimpleURS n k A := by
 classical
 let S:Finset (Perm (Fin n)):=univ.filter (fun g=>g∈G)
 have hSc:S.card=k*n:=by rw[←Fintype.card_subtype,←Nat.card_eq_fintype_card,l]
 exact ar hn hSc (aH G o)
private theorem a4 : ∀ s : ℕ,
  ∃ A : Fin (1 * 2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s), IsSimpleURS (2 ^ s) 1 A := by
 intro s;let V:=Fin s→ZMod 2
 have hV:Fintype.card V=2^s:=by simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin]
 obtain⟨e⟩:Nonempty (Fin (2^s)≃V):=⟨Fintype.equivOfCardEq (by rw[Fintype.card_fin,hV])⟩
 let rE:Fin (1*2^s)≃V:=(finCongr (one_mul (2^s))).trans e
 let A:Fin (1*2^s)→Fin (2^s)→Fin (2^s):=fun i j=>e.symm (rE i+e j)
 have huniq:∀x y:V,(univ.filter (fun i:Fin (1*2^s)=>rE i+x=y)).card=1:=by
  intro x y;rw[card_eq_one]
  refine⟨rE.symm (y-x),?_⟩
  ext i;simp only[mem_filter,mem_univ,true_and,mem_singleton]
  exact⟨fun h=>rE.injective (by rw[rE.apply_symm_apply,←h,add_sub_cancel_right]),
    fun h=>by rw[h,rE.apply_symm_apply,sub_add_cancel]⟩
 have htwo:∀v:V,v+v=0:=fun v=>funext fun t=>by
  change v t+v t=0;have h2:(2:ZMod 2)=0:=rfl
  calc v t+v t=2*v t:=(two_mul (v t)).symm
    _ = 0:=by rw[h2,zero_mul]
 refine⟨A,⟨fun i=>e.symm.bijective.comp ((Equiv.addLeft (rE i)).bijective.comp e.bijective),
  fun j p => ?_,fun j1 j2 _ p q => ?_⟩,fun q0 q4 h => ?_⟩
 · have he:∀i,A i j=p↔rE i+e j=e p:=fun i=>symm_apply_eq e
   simp only[he,huniq]
 · simp only[bivariateFreq]
   let shift:V:=e p+e q
   have hstep:∀(a b u:V),u+e j1=a→u+e j2=b→(u+(a+b))+e j1=b∧(u+(a+b))+e j2=a:=fun a b u Y Z=>by
    constructor
    · calc (u+(a+b))+e j1=(u+e j1)+a+b:=by abel
        _ = (a+a)+b:=by rw[Y]
        _ = b:=by rw[htwo,zero_add]
    · calc (u+(a+b))+e j2=(u+e j2)+b+a:=by abel
        _ = (b+b)+a:=by rw[Z]
        _ = a:=by rw[htwo,zero_add]
   refine card_bij (fun i _ => rE.symm (rE i+shift)) (fun i hi => ?_)
    (fun q0 _ q4 _ h=>rE.injective (add_right_cancel (rE.symm.injective h)))
    (fun i hi=>⟨rE.symm (rE i+shift),?_,?_⟩)
   · rcases(mem_filter.mp hi).2 with⟨Y,Z⟩
     rcases hstep (e p) (e q) (rE i) ((symm_apply_eq e).mp Y)
      ((symm_apply_eq e).mp Z)with⟨l,o⟩
     refine mem_filter.mpr ⟨mem_univ _,(symm_apply_eq e).mpr ?_,(symm_apply_eq e).mpr ?_⟩
     · rw[rE.apply_symm_apply];exact l
     · rw[rE.apply_symm_apply];exact o
   · rcases(mem_filter.mp hi).2 with⟨Y,Z⟩
     rcases hstep (e q) (e p) (rE i) ((symm_apply_eq e).mp Y)
      ((symm_apply_eq e).mp Z)with⟨l,o⟩
     have hsc:shift=e q+e p:=add_comm (e p) (e q)
     refine mem_filter.mpr ⟨mem_univ _,(symm_apply_eq e).mpr ?_,(symm_apply_eq e).mpr ?_⟩
     · rw[rE.apply_symm_apply,hsc];exact l
     · rw[rE.apply_symm_apply,hsc];exact o
   · apply rE.injective
     rw[rE.apply_symm_apply,rE.apply_symm_apply,add_assoc,htwo,add_zero]
 · have h0:=e.symm.injective (congrFun h (e.symm 0))
   simp only[apply_symm_apply,add_zero]at h0;exact rE.injective h0
private theorem cL {F : Type*} [Field F] [Fintype F] (l : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
 intro h2
 have hfpf:∀x:F,x+1≠x∧(x+1)+1=x:=fun x =>
  ⟨fun h=>one_ne_zero (add_left_cancel (h.trans (add_zero x).symm)),
   by rw[add_assoc,show(1:F)+1=2 from one_add_one_eq_two,h2,add_zero]⟩
 have hev:∀S:Finset F,(∀x∈S,x+1∈S)→Even S.card:=by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
   intro o
   by_cases hemp:S = ∅
   · rw[hemp,card_empty];exact Even.zero
   · obtain⟨x,hx⟩:=nonempty_iff_ne_empty.mpr hemp
     have hy:x+1∈S:=o x hx;have hne:x+1≠x:=(hfpf x).1;let T:Finset F:=(S.erase x).erase (x+1)
     have hsub:T ⊂ S:=Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
       fun h=>(notMem_erase x S) (Finset.mem_of_mem_erase (h.symm▸hx))⟩
     have hTcl:∀z∈T,z+1∈T:=fun z hz=>by
      have hz1:=mem_erase.mp hz;have hz2:=mem_erase.mp hz1.2
      refine mem_erase.mpr ⟨fun e=>hz2.1 (add_right_cancel e),
       mem_erase.mpr ⟨fun e=>hz1.1 ?_,o z hz2.2⟩⟩
      rw[←e,(hfpf z).2]
     have hcard:S.card=T.card+2:=by
      have hc1:(S.erase x).card=T.card+1:=(card_erase_add_one (mem_erase.mpr ⟨hne,hy⟩)).symm
      have hc2:S.card=(S.erase x).card+1:=(card_erase_add_one hx).symm;omega
     rw[hcard]
     exact(ih T hsub hTcl).add even_two
 exact(Nat.not_even_iff_odd.mpr l) (hev univ fun _ _ => mem_univ _)
private def aY (F : Type*) [Field F] : Set ((F × F) × (F × F)) :=
 {M | M.1.1 * M.2.2 - M.1.2 * M.2.1 = 1}
private def aF {F : Type*} [Field F] (M N : (F × F) × (F × F)) : (F × F) × (F × F) :=
 ((M.1.1 * N.1.1 + M.1.2 * N.2.1, M.1.1 * N.1.2 + M.1.2 * N.2.2),
  (M.2.1 * N.1.1 + M.2.2 * N.2.1, M.2.1 * N.1.2 + M.2.2 * N.2.2))
private def bP {F : Type*} [Field F] (M : (F × F) × (F × F)) : (F × F) × (F × F) :=
 ((M.2.2, -M.1.2), (-M.2.1, M.1.1))
private theorem d7 {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
  (univ.filter (fun M : (F × F) × (F × F) => M.1.1 * M.2.2 - M.1.2 * M.2.1 = 1)).card =
  Fintype.card F * (Fintype.card F ^ 2 - 1) := by
 set q:=Fintype.card F;have hq1:1≤q:=Fintype.card_pos
 let l:=univ.filter (fun M:(F×F)×(F×F)=>M.1.1≠0∧M.1.1*M.2.2-M.1.2*M.2.1=1)
 let o:=univ.filter (fun M:(F×F)×(F×F)=>M.1.1=0∧M.1.1*M.2.2-M.1.2*M.2.1=1)
 have hu:univ.filter (fun M:(F×F)×(F×F)=>M.1.1*M.2.2-M.1.2*M.2.1=1)=l∪o:=by
  ext M;simp only[l,o,mem_union,mem_filter,mem_univ,true_and]
  by_cases h:M.1.1=0<;>simp only[h,ne_eq,not_true_eq_false,not_false_eq_true,
   true_and,false_and,or_false,false_or]
 have hd:Disjoint l o:=disjoint_left.mpr fun M q7 q8 =>
  (mem_filter.mp q7).2.1 (mem_filter.mp q8).2.1
 have hnz:(univ.erase (0:F)).card=q-1:=by rw[card_erase_of_mem (mem_univ 0),card_univ]
 have q4:l.card=(q-1)*(q*q):=by
  let U:Finset F:=univ;let T:Finset (F×(F×F)):=(U.erase 0) ×ˢ (U ×ˢ U)
  have hTc:T.card=(q-1)*(q*q):=by simp only[T,U,card_product,hnz,card_univ,q]
  rw[←hTc];refine card_bij (fun M _ => (M.1.1,(M.1.2,M.2.1))) ?_ ?_ ?_
  · intro M hM
    exact mem_product.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hM).2.1,
     mem_univ _⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  · intro M1 q7 M2 q8 h
    rcases(mem_filter.mp q7).2 with⟨ha,d9⟩
    rcases(mem_filter.mp q8).2 with⟨_,q6⟩
    have ea:M1.1.1=M2.1.1:=(Prod.mk.inj h).1
    have eb:M1.1.2=M2.1.2:=(Prod.mk.inj (Prod.mk.inj h).2).1
    have ec:M1.2.1=M2.2.1:=(Prod.mk.inj (Prod.mk.inj h).2).2
    have ed:M1.2.2=M2.2.2:=mul_left_cancel₀ ha (by
     rw[←ea,←eb,←ec]at q6
     linear_combination d9-q6)
    exact Prod.ext (Prod.ext ea eb) (Prod.ext ec ed)
  · rintro⟨a,b,c⟩ ht
    have ha:a≠0:=(mem_erase.mp (mem_product.mp ht).1).1
    refine⟨((a,b),(c,(1+b*c)/a)),mem_filter.mpr ⟨mem_univ _,ha,?_⟩,
     rfl⟩
    dsimp only;rw[mul_div_cancel₀ _ ha];ring
 have q5:o.card=(q-1)*q:=by
  let T:=(univ.erase (0:F)) ×ˢ (univ:Finset F)
  have hTc:T.card=(q-1)*q:=by simp only[T,card_product,hnz,card_univ,q]
  rw[←hTc];refine card_bij (fun M _ => (M.1.2,M.2.2)) ?_ ?_ ?_
  · intro M hM
    rcases(mem_filter.mp hM).2 with⟨ha,e6⟩
    have hb:M.1.2≠0:=fun h=>by rw[ha,h,zero_mul,zero_mul,sub_zero]at e6;exact zero_ne_one e6
    exact mem_product.mpr ⟨mem_erase.mpr ⟨hb,mem_univ _⟩,mem_univ _⟩
  · intro M1 q7 M2 q8 h
    rcases(mem_filter.mp q7).2 with⟨Y,d9⟩
    rcases(mem_filter.mp q8).2 with⟨Z,q6⟩
    have q0:M1.1.2≠0:=fun e=>by rw[Y,e,zero_mul,zero_mul,sub_zero]at d9;exact zero_ne_one d9
    have eb:M1.1.2=M2.1.2:=(Prod.mk.inj h).1;have ed:M1.2.2=M2.2.2:=(Prod.mk.inj h).2
    have ec:M1.2.1=M2.2.1:=mul_left_cancel₀ q0 (by
     rw[Y,zero_mul,zero_sub]at d9;rw[Z,zero_mul,zero_sub,←eb]at q6
     linear_combination q6-d9)
    exact Prod.ext (Prod.ext (Y.trans Z.symm) eb) (Prod.ext ec ed)
  · rintro⟨b,d⟩ ht
    have hb:b≠0:=(mem_erase.mp (mem_product.mp ht).1).1
    refine⟨((0,b),(-b⁻¹,d)),mem_filter.mpr ⟨mem_univ _,rfl,?_⟩,rfl⟩
    dsimp only;rw[zero_mul,mul_neg,mul_inv_cancel₀ hb];ring
 rw[hu,card_union_of_disjoint hd,q4,q5]
 obtain⟨u,e7⟩:=Nat.exists_eq_add_of_le hq1
 rw[e7,show 1+u-1=u from by omega,
  show(1+u)^2-1=u*(u+2)from by
   rw[show(1+u)^2=1+(u*(u+2))from by ring];omega]
 ring
private def ai {F : Type*} [Field F] [DecidableEq F] (M : (F × F) × (F × F)) : Option F → Option F
 | none => if M.2.1 = 0 then none else some (M.1.1 / M.2.1)
 | some z =>
  if M.2.1 * z + M.2.2 = 0 then none
  else some ((M.1.1 * z + M.1.2) / (M.2.1 * z + M.2.2))
private theorem bd {F : Type*} [Field F] [DecidableEq F]
  {M N : (F × F) × (F × F)} (hM : M ∈ aY F) (hN : N ∈ aY F) (x : Option F) :
  ai M (ai N x) = ai (aF M N) x := by
 rcases M with⟨⟨a,b⟩,⟨c,d⟩⟩
 rcases N with⟨⟨e,f⟩,⟨g,h⟩⟩
 change a*d-b*c=1 at hM;change e*h-f*g=1 at hN
 cases x with
 | none =>
  by_cases hg:g=0
  · have he:e≠0:=fun o=>by
      rw[hg,o]at hN;norm_num at hN
    have hiff:c*e+d*g=0↔c=0:=by
     rw[hg,mul_zero,add_zero,mul_eq_zero]
     exact⟨fun hc=>hc.resolve_right he,Or.inl⟩
    by_cases hc:c=0
    · have hce:c*e+d*g=0:=hiff.mpr hc
      dsimp only[ai,aF];rw[if_pos hg];dsimp only[ai];rw[if_pos hc,if_pos hce]
    · have hce:c*e+d*g≠0:=fun k=>hc (hiff.mp k)
      dsimp only[ai,aF];rw[if_pos hg];dsimp only[ai]
      rw[if_neg hc,if_neg hce,hg,mul_zero,add_zero];exact congrArg some (by field_simp;ring)
  · dsimp only[ai,aF]
    rw[if_neg hg];dsimp only[ai];have hden:c*(e/g)+d=(c*e+d*g)/g:=by field_simp
    have hnum:a*(e/g)+b=(a*e+b*g)/g:=by field_simp
    by_cases hce:c*e+d*g=0
    · have hd0:c*(e/g)+d=0:=by rw[hden,hce,zero_div]
      rw[if_pos hd0,if_pos hce]
    · have hd0:c*(e/g)+d≠0:=by rw[hden];exact div_ne_zero hce hg
      rw[if_neg hd0,if_neg hce,hnum,hden];exact congrArg some (by field_simp)
 | some z =>
  set den:F:=g*z+h
  set num:F:=e*z+f
  have hlin1:(a*e+b*g)*z+(a*f+b*h)=a*num+b*den:=by dsimp only[num,den];ring
  have hlin2:(c*e+d*g)*z+(c*f+d*h)=c*num+d*den:=by dsimp only[num,den];ring
  by_cases hden0:den=0
  · have hnum0:num≠0:=fun l=>by
      have : e*den-g*num=1:=by
       calc e*den-g*num=e*h-f*g:=by dsimp only[num,den];ring
         _ = 1:=hN
      rw[hden0,l,mul_zero,mul_zero,sub_zero]at this;exact zero_ne_one this
    simp only[ai,aF,show g*z+h=den from rfl,hlin1,hlin2,hden0,mul_zero,add_zero,↓reduceIte]
    by_cases hc:c=0
    · simp only[hc,zero_mul,↓reduceIte]
    · have hcn:c*num≠0:=mul_ne_zero hc hnum0
      simp only[hc,hcn,↓reduceIte,Option.some.injEq]
      exact(mul_div_mul_right a c hnum0).symm
  · simp only[ai,aF,show g*z+h=den from rfl,show e*z+f=num from rfl,hlin1,hlin2,hden0,↓reduceIte]
    have hd2:c*(num/den)+d=(c*num+d*den)/den:=by field_simp
    have hn2:a*(num/den)+b=(a*num+b*den)/den:=by field_simp
    by_cases hcd:c*num+d*den=0
    · have hdz:c*(num/den)+d=0:=by rw[hd2,hcd,zero_div]
      rw[if_pos hdz,if_pos hcd]
    · have hdz:c*(num/den)+d≠0:=by rw[hd2];exact div_ne_zero hcd hden0
      rw[if_neg hdz,if_neg hcd,hn2,hd2];exact congrArg some (by field_simp)
private theorem bF {F : Type*} [Field F] [DecidableEq F] (x : Option F) :
  ai (((1 : F), 0), (0, 1)) x = x := by
 cases x with
 | none=>simp only[ai,↓reduceIte]
 | some z =>
  simp only[ai,zero_mul,zero_add,one_ne_zero,↓reduceIte,one_mul,add_zero,div_one]
private theorem cq {F : Type*} [Field F] [DecidableEq F] {M : (F × F) × (F × F)} (hM : M ∈ aY F) :
  (∀ x : Option F, ai M x = x) ↔ M = ((1, 0), (0, 1)) ∨ M = ((-1, 0), (0, -1)) := by
 rcases M with⟨⟨a,b⟩,⟨c,d⟩⟩
 change a*d-b*c=1 at hM
 constructor
 · intro l
   have hinf:=l none;have hc:c=0:=by by_contra hne;simp only[ai,hne,↓reduceIte]at hinf;cases hinf
   subst hc;rw[mul_zero,sub_zero]at hM
   have hd:d≠0:=right_ne_zero_of_mul_eq_one hM;have h0:=l (some 0)
   dsimp only[ai]at h0;rw[zero_mul,zero_add,if_neg hd,mul_zero,zero_add]at h0
   have hb:b=0:=(div_eq_zero_iff.mp (Option.some.inj h0)).resolve_right hd;subst hb
   have h1:=l (some 1);dsimp only[ai]at h1;rw[zero_mul,zero_add,if_neg hd,mul_one,add_zero]at h1
   have had:a=d:=(div_eq_one_iff_eq hd).mp (Option.some.inj h1);subst had
   have hsq:a^2=1:=by rw[sq];exact hM
   rcases sq_eq_one_iff.mp hsq with ha|ha
   · rw[ha];exact Or.inl rfl
   · rw[ha];exact Or.inr rfl
 · rintro(h|h)
   · rw[h];exact bF
   · rw[h];intro x
     cases x with
     | none=>simp only[ai,↓reduceIte]
     | some z =>
      have hn1:(-1:F)≠0:=neg_ne_zero.mpr one_ne_zero
      simp only[ai,zero_mul,zero_add,hn1,↓reduceIte,add_zero,Option.some.injEq]
      field_simp
private theorem bH {F : Type*} [Field F] [Fintype F] (e9 : Fintype.card F % 4 = 3) :
  let q := Fintype.card F;let k := q * (q - 1) / 2
  Odd k ∧ ∃ G : Subgroup (Perm (Fin (q + 1))),
   Nat.card G = k * (q + 1) ∧ IsGenerouslyTransitive G := by
 classical
 intro q k;have hodd_q:Odd q:=⟨2*(q/4)+1,by omega⟩
 have hodd_k:Odd k:=by
  set t:=q/4;have hq:q=4*t+3:=by omega
  have hk:k=(4*t+3)*(2*t+1):=by
   dsimp only[k]
   rw[hq,show 4*t+3-1=2*(2*t+1)from by omega,
    show(4*t+3)*(2*(2*t+1))=2*((4*t+3)*(2*t+1))from by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  rw[hk];exact Odd.mul (⟨2*t+1,by omega⟩:Odd (4*t+3)) ⟨t,by omega⟩
 refine⟨hodd_k,?_⟩
 have h2:(2:F)≠0:=cL hodd_q
 obtain⟨e⟩:Nonempty (Option F≃Fin (q+1)) :=
  ⟨Fintype.equivOfCardEq (by rw[Fintype.card_option,Fintype.card_fin])⟩
 have hmul_mem:∀{M N},M∈aY F→N∈aY F→aF M N∈aY F:=by
  rintro⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e',f⟩,⟨g,h⟩⟩ hM hN
  change a*d-b*c=1 at hM;change e'*h-f*g=1 at hN
  change(a*e'+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e'+d*g)=1
  calc (a*e'+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e'+d*g)
      = (a*d-b*c)*(e'*h-f*g):=by ring
    _ = 1:=by rw[hM,hN,one_mul]
 have hinv_mem:∀{M},M∈aY F→bP M∈aY F:=by
  rintro⟨⟨a,b⟩,⟨c,d⟩⟩ hM
  change a*d-b*c=1 at hM;change d*a-(-b)*(-c)=1
  linear_combination hM
 have hmul_inv:∀{M},M∈aY F→aF M (bP M)=((1,0),(0,1)):=by
  rintro⟨⟨a,b⟩,⟨c,d⟩⟩ hM
  change a*d-b*c=1 at hM
  ext<;>dsimp only[aF,bP]<;>first|linear_combination hM|ring
 have hinv_mul:∀{M},M∈aY F→aF (bP M) M=((1,0),(0,1)):=by
  rintro⟨⟨a,b⟩,⟨c,d⟩⟩ hM
  change a*d-b*c=1 at hM
  ext<;>dsimp only[aF,bP]<;>first|linear_combination hM|ring
 have hid_mem:(((1:F),0),(0,1))∈aY F:=by change(1:F)*1-0*0=1;norm_num
 let toPerm:∀M,M∈aY F→Perm (Fin (q+1)):=fun M hM =>
  let mp:Perm (Option F) :=
   { toFun:=ai M
     invFun:=ai (bP M)
     left_inv:=fun x=>by rw[bd (hinv_mem hM) hM,hinv_mul hM,bF]
     right_inv:=fun x=>by rw[bd hM (hinv_mem hM),hmul_inv hM,bF] }
  e.symm.trans (mp.trans e)
 have htoP_mul:∀{M N} (hM:M∈aY F) (hN:N∈aY F),
   toPerm (aF M N) (hmul_mem hM hN)=toPerm M hM*toPerm N hN:=by
  intro M N hM hN;ext x
  change(e (ai (aF M N) (e.symm x))).1=(e (ai M (e.symm (e (ai N (e.symm x)))))).1
  rw[e.symm_apply_apply,bd hM hN]
 let G:Subgroup (Perm (Fin (q+1))) :=
  { carrier:={g|∃M,∃hM : M∈aY F,toPerm M hM=g}
    one_mem':=⟨((1,0),(0,1)),hid_mem,by
      ext x;change(e (ai _ (e.symm x))).1=x.1
      rw[bF,e.apply_symm_apply]⟩
    mul_mem':=by
      rintro _ _ ⟨M,hM,rfl⟩ ⟨N,hN,rfl⟩
      exact⟨aF M N,hmul_mem hM hN,htoP_mul hM hN⟩
    inv_mem':=by
      rintro _ ⟨M,hM,rfl⟩
      refine⟨bP M,hinv_mem hM,?_⟩
      apply mul_left_cancel (a:=toPerm M hM)
      rw[←htoP_mul hM (hinv_mem hM),mul_inv_cancel];ext x
      change(e (ai (aF M (bP M)) (e.symm x))).1=x.1
      rw[hmul_inv hM,bF,e.apply_symm_apply] }
 have hfiber:∀g∈G,(univ.filter (fun M:(F×F)×(F×F) => ∃hM : M∈aY F,toPerm M hM=g)).card=2:=by
  rintro _ ⟨M0,Y,rfl⟩;let negM:(F×F)×(F×F):=((-M0.1.1,-M0.1.2),(-M0.2.1,-M0.2.2))
  have e6:M0≠negM:=by
   intro h;have h1:M0.1.1 = -M0.1.1:=congrArg (fun X:(F×F)×(F×F)=>X.1.1) h
   have d9:M0.1.2 = -M0.1.2:=congrArg (fun X:(F×F)×(F×F)=>X.1.2) h
   have ha0:M0.1.1=0:=mul_left_cancel₀ h2 (by linear_combination h1)
   have hb0:M0.1.2=0:=mul_left_cancel₀ h2 (by linear_combination d9)
   have hd:=Y;change M0.1.1*M0.2.2-M0.1.2*M0.2.1=1 at hd
   rw[ha0,hb0,zero_mul,zero_mul,sub_zero]at hd;exact zero_ne_one hd
  have hset:univ.filter (fun M:(F×F)×(F×F) => ∃hM : M∈aY F,toPerm M hM=toPerm M0 Y)={M0,negM}:=by
   ext M;simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
   constructor
   · rintro⟨hM,heq⟩
     have hid_eq:∀x,ai (aF (bP M0) M) x=x:=fun x=>by
      rw[←bd (hinv_mem Y) hM]
      have hx:ai M x=ai M0 x:=e.injective (by
       have h0:(toPerm M hM) (e x)=(toPerm M0 Y) (e x) :=
        congrArg (fun p:Perm (Fin (q+1))=>p (e x)) heq
       change e (ai M (e.symm (e x)))=e (ai M0 (e.symm (e x))) at h0
       rwa[e.symm_apply_apply]at h0)
      rw[hx,bd (hinv_mem Y) Y,hinv_mul Y,bF]
     rcases(cq (hmul_mem (hinv_mem Y) hM)).mp hid_eq with h1|h1
     · left
       calc M=aF ((1,0),(0,1)) M:=by
             rcases M with⟨⟨_,_⟩,⟨_,_⟩⟩;ext<;>dsimp only[aF]<;>ring
         _ = aF (aF M0 (bP M0)) M:=by rw[hmul_inv Y]
         _ = aF M0 (aF (bP M0) M):=by
             rcases M0 with⟨⟨_,_⟩,⟨_,_⟩⟩;rcases M with⟨⟨_,_⟩,⟨_,_⟩⟩
             ext<;>dsimp only[aF,bP]<;>ring
         _ = aF M0 ((1,0),(0,1)):=by rw[h1]
         _ = M0:=by rcases M0 with⟨⟨_,_⟩,⟨_,_⟩⟩;ext<;>dsimp only[aF]<;>ring
     · right
       calc M=aF ((1,0),(0,1)) M:=by
             rcases M with⟨⟨_,_⟩,⟨_,_⟩⟩;ext<;>dsimp only[aF]<;>ring
         _ = aF (aF M0 (bP M0)) M:=by rw[hmul_inv Y]
         _ = aF M0 (aF (bP M0) M):=by
             rcases M0 with⟨⟨_,_⟩,⟨_,_⟩⟩;rcases M with⟨⟨_,_⟩,⟨_,_⟩⟩
             ext<;>dsimp only[aF,bP]<;>ring
         _ = aF M0 ((-1,0),(0,-1)):=by rw[h1]
         _ = negM:=by rcases M0 with⟨⟨_,_⟩,⟨_,_⟩⟩;ext<;>dsimp only[aF,negM]<;>ring
   · rintro(rfl|rfl)
     · exact⟨Y,rfl⟩
     · have hn1:(((-1:F),0),(0,-1))∈aY F:=by
         change(-1:F)*(-1)-0*0=1;norm_num
       have hneg_eq:negM=aF M0 ((-1,0),(0,-1)):=by
        rcases M0 with⟨⟨_,_⟩,⟨_,_⟩⟩;ext<;>dsimp only[aF,negM]<;>ring
       have hnM:negM∈aY F:=hneg_eq▸hmul_mem Y hn1
       refine⟨hnM,?_⟩
       ext x
       change(e (ai negM (e.symm x))).1=(e (ai M0 (e.symm x))).1
       rw[hneg_eq,←bd Y hn1,(cq hn1).mpr (Or.inr rfl) (e.symm x)]
  rw[hset,Finset.card_pair e6]
 have hcardG:Nat.card G=k*(q+1):=by
  let GS:Finset (Perm (Fin (q+1))):=univ.filter (fun g=>g∈G)
  let SL:Finset ((F×F)×(F×F)):=univ.filter (fun M=>M.1.1*M.2.2-M.1.2*M.2.1=1)
  have hpart:SL.card=2*GS.card:=by
   have hbi:SL=GS.biUnion (fun g=>univ.filter (fun M => ∃hM : M∈aY F,toPerm M hM=g)):=by
    ext M;simp only[SL,GS,mem_biUnion,mem_filter,mem_univ,true_and]
    exact⟨fun h=>⟨toPerm M h,⟨M,h,rfl⟩,h,rfl⟩,fun⟨_,_,h,_⟩=>h⟩
   rw[hbi,card_biUnion]
   · have hs:∀g∈GS,(univ.filter (fun M => ∃hM : M∈aY F,toPerm M hM=g)).card=2 :=
       fun g hg=>hfiber g (mem_filter.mp hg).2
     rw[sum_congr rfl hs,sum_const,smul_eq_mul,mul_comm]
   · intro l _ o _ e6
     refine disjoint_left.mpr fun M Z q0 => ?_
     rcases(mem_filter.mp Z).2 with⟨_,rfl⟩
     rcases(mem_filter.mp q0).2 with⟨_,rfl⟩
     exact e6 rfl
  have hSL:SL.card=2*(k*(q+1)):=by
   have hsc:SL.card=Fintype.card F*(Fintype.card F^2-1):=d7 (F:=F);rw[hsc]
   set t:=Fintype.card F/4;have hq:Fintype.card F=4*t+3:=by omega
   have hk:k=(4*t+3)*(2*t+1):=by
    dsimp only[k,q]
    rw[hq,show 4*t+3-1=2*(2*t+1)from by omega,
     show(4*t+3)*(2*(2*t+1))=2*((4*t+3)*(2*t+1))from by ring,
     Nat.mul_div_cancel_left _ (by omega)]
   dsimp only[q];rw[hq,hk,show(4*t+3)^2-1=4*(2*t+1)*(2*t+2)from by
    rw[show(4*t+3)^2=4*(2*t+1)*(2*t+2)+1 from by ring];omega]
   ring
  have hGSc:GS.card=k*(q+1):=Nat.eq_of_mul_eq_mul_left (by omega) (hpart.symm.trans hSL)
  rw[Nat.card_eq_fintype_card,Fintype.card_subtype];exact hGSc
 have hswap:∀x y:Option F,x≠y→∃M,∃hM : M∈aY F,ai M x=y∧ai M y=x:=by
  have hinf_some:∀y:F,∃M,∃hM : M∈aY F,ai M none=some y∧ai M (some y)=none:=by
   intro y
   refine⟨((y,-y^2-1),(1,-y)),
    by change y*(-y)-(-y^2-1)*1=1;ring,?_,?_⟩
   · simp only[ai,one_ne_zero,↓reduceIte,div_one]
   · simp only[ai,one_mul,add_neg_cancel,↓reduceIte]
  intro x y e7
  cases x with
  | none =>
   cases y with
   | none=>exact absurd rfl e7|some y=>exact hinf_some y
  | some x =>
   cases y with
   | none =>
    obtain⟨M,hM,h1,d9⟩:=hinf_some x
    exact⟨M,hM,d9,h1⟩
   | some y =>
    have e6:x-y≠0:=sub_ne_zero.mpr fun h=>e7 (congrArg some h)
    let M:(F×F)×(F×F):=(((x+y)/(x-y),-(x^2+y^2)/(x-y)),(2/(x-y),-(x+y)/(x-y)))
    have hM:M∈aY F:=by
     change((x+y)/(x-y))*(-(x+y)/(x-y))-(-(x^2+y^2)/(x-y))*(2/(x-y))=1
     field_simp;ring
    refine⟨M,hM,?_,?_⟩
    · have hd:(2/(x-y))*x + -(x+y)/(x-y)=1:=by field_simp;ring
      have hn:((x+y)/(x-y))*x + -(x^2+y^2)/(x-y)=y:=by field_simp;ring
      simp only[ai,M,hd,hn,one_ne_zero,↓reduceIte,div_one]
    · have hd:(2/(x-y))*y + -(x+y)/(x-y) = -1:=by field_simp;ring
      have hn:((x+y)/(x-y))*y + -(x^2+y^2)/(x-y) = -x:=by field_simp;ring
      have hn1:(-1:F)≠0:=neg_ne_zero.mpr one_ne_zero
      simp only[ai,M,hd,hn,hn1,↓reduceIte,Option.some.injEq]
      field_simp
 have hswap':∀u v:Fin (q+1),u≠v→∃g∈G,g u=v∧g v=u:=by
  intro u v e8
  obtain⟨M,hM,h1,d9⟩:=hswap (e.symm u) (e.symm v) (e.symm.injective.ne e8)
  refine⟨toPerm M hM,⟨M,hM,rfl⟩,?_,?_⟩
  · change e (ai M (e.symm u))=v;rw[h1,e.apply_symm_apply]
  · change e (ai M (e.symm v))=u;rw[d9,e.apply_symm_apply]
 refine⟨G,hcardG,⟨fun u v => ?_,hswap'⟩⟩
 by_cases h:u=v
 · subst h;exact⟨1,G.one_mem,rfl⟩
 · obtain⟨g,hg,h1,_⟩:=hswap' u v h;exact⟨g,hg,h1⟩
private theorem cc (N : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ N ≤ p := by
 let M:ℕ:=4*(N+1).factorial-1;have hf1:1≤(N+1).factorial:=Nat.factorial_pos (N+1)
 have hM3:M % 4=3:=by dsimp only[M];omega
 have hex:∀m:ℕ,m % 4=3→∃p : ℕ,Nat.Prime p∧p∣m∧p % 4=3:=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
   intro hm;have hm2:2≤m:=by omega
   let p:=m.minFac;have hp:Nat.Prime p:=Nat.minFac_prime (by omega);have hdvd:p∣m:=Nat.minFac_dvd m
   obtain⟨q,hq⟩:=hdvd
   have hp2:p≠2:=fun h=>by rw[h]at hq;omega
   have hpodd:=hp.eq_two_or_odd.resolve_left hp2
   by_cases l:p % 4=3
   · exact⟨p,hp,⟨q,hq⟩,l⟩
   · have hp1:p % 4=1:=by omega
     have hq3:q % 4=3:=by
      have hmul:(p*q) % 4=((p % 4)*(q % 4)) % 4:=Nat.mul_mod p q 4;rw[←hq,hm,hp1,one_mul]at hmul
      omega
     have hqlt:q<m:=by
      have hp_gt:1<p:=hp.one_lt;have hq_pos:0<q:=by omega
      calc q=1*q:=(one_mul q).symm
        _ < p*q:=Nat.mul_lt_mul_of_pos_right hp_gt hq_pos
        _ = m:=hq.symm
     obtain⟨r,hr,o,Y⟩:=ih q hqlt hq3
     exact⟨r,hr,dvd_trans o ⟨p,by rw[hq,mul_comm]⟩,Y⟩
 obtain⟨p,hp,Z,l⟩:=hex M hM3
 refine⟨p,hp,l,?_⟩
 by_contra hlt
 have hle:p≤N+1:=by omega
 have hpf:p∣(N+1).factorial:=Nat.dvd_factorial hp.pos hle
 have hp4f:p∣4*(N+1).factorial:=dvd_mul_of_dvd_right hpf 4
 have h1:p∣1:=by
  have hadd:M+1=4*(N+1).factorial:=by dsimp only[M];omega
  exact(Nat.dvd_add_right Z).mp (hadd▸hp4f)
 exact hp.not_dvd_one h1
private theorem av {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
  (hk : Odd k) (hA : ∃ A : Fin (k * n) → Fin n → Fin n, IsSimpleURS n k A) :
  Odd (minOddURSSimp n) ∧
   (∃ A : Fin (minOddURSSimp n * n) → Fin n → Fin n, IsSimpleURS n (minOddURSSimp n) A) ∧
   minOddURS n ≤ minOddURSSimp n ∧ minOddURSSimp n ≤ k := by
 let S:Set ℕ:={m:ℕ|0<m∧Odd m∧∃A : Fin (m*n)→Fin n→Fin n,IsSimpleURS n m A}
 have hmem:k∈S:=⟨Odd.pos hk,hk,hA⟩
 rcases Nat.sInf_mem ⟨k,hmem⟩with⟨_,hod,⟨A0,hA0⟩⟩
 have hle_u:minOddURS n≤minOddURSSimp n:=((aC hn he).2.2.2.2 (minOddURSSimp n) hod).mp ⟨A0,hA0.1⟩
 exact⟨hod,⟨A0,hA0⟩,hle_u,Nat.sInf_le hmem⟩
end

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
  constructor
  · intro F _ _ hmod
    set q:=Fintype.card F;set k:=q*(q-1)/2
    rcases bH (F:=F) hmod with⟨hod,⟨G,hcG,hgt⟩⟩
    refine⟨hod,⟨G,hcG,hgt⟩,fun s => ?_⟩
    obtain⟨A₂,hA₂⟩:=aM (by omega:2≤q+1) G hcG hgt
    obtain⟨A₁,hA₁⟩:=a4 s
    have hprod:∃A,IsSimpleURS (2^s*(q+1)) (1*k) A :=
      ⟨aJ A₁ A₂,bV Nat.one_le_two_pow (by omega) hA₁ hA₂⟩
    rw[one_mul]at hprod
    have hn:2≤2^s*(q+1):=by
      calc 2≤1*(q+1):=by omega
        _ ≤ 2^s*(q+1):=Nat.mul_le_mul_right _ Nat.one_le_two_pow
    have he:Even (2^s*(q+1)):=Even.mul_left ⟨(q+1)/2,by omega⟩ _
    rcases av hn he hod hprod with⟨_,_,h1,h2⟩
    exact⟨hprod,h1,h2⟩
  · intro N
    obtain⟨p,hp,hp3,hpN⟩:=cc N
    have hzp:∀[Fact p.Prime],Odd (p*(p-1)/2)∧∃G : Subgroup (Equiv.Perm (Fin (p+1))),
          Nat.card G=(p*(p-1)/2)*(p+1)∧IsGenerouslyTransitive G:=by
      intro _;have hcard:Fintype.card (ZMod p)=p:=ZMod.card p
      have hres:=bH (F:=ZMod p) (by rw[hcard];exact hp3);dsimp only at hres;rwa[hcard]at hres
    rcases @hzp ⟨hp⟩with⟨hod,⟨G,hcG,hgt⟩⟩
    have hch:p*(p-1)/2=p.choose 2:=(Nat.choose_two_right p).symm;rw[hch]at hod hcG
    have hS:=aM (by omega:2≤p+1) G hcG hgt;have hev:Even (p+1):=⟨(p+1)/2,by omega⟩
    rcases av (by omega) hev hod hS with⟨_,_,h1,h2⟩
    exact⟨p,hp,hp3,by omega,hev,hod,hS,h1,h2⟩
/-! ### Pillar III: Pairwise-Distinct Rows, Duality, Exact Spectra, and Dihedral Coset Surgery -/
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem dB (n : ℕ) : IsSetURS (univ : Finset (Perm (Fin n))) := by
 intro j1 j2 _ p q
 by_cases hpq:p=q
 · subst hpq;rfl
 · let s:Perm (Fin n):=swap p q
   refine card_bij (fun g _ => s*g) (fun g hg => ?_)
    (fun _ _ _ _ h=>mul_left_cancel h) (fun g hg=>⟨s*g,?_,?_⟩)
   · rcases(mem_filter.mp hg).2 with⟨l,o⟩
     refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
     · simp only[s,Perm.coe_mul,comp_apply,l,swap_apply_left]
     · simp only[s,Perm.coe_mul,comp_apply,o,swap_apply_right]
   · rcases(mem_filter.mp hg).2 with⟨l,o⟩
     refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
     · simp only[s,Perm.coe_mul,comp_apply,l,swap_apply_right]
     · simp only[s,Perm.coe_mul,comp_apply,o,swap_apply_left]
   · ext x;simp only[s,Perm.coe_mul,comp_apply,Equiv.swap_apply_self]
private theorem cT {n : ℕ} {S T : Finset (Perm (Fin n))} (hd : Disjoint S T)
  (hS : IsSetURS S) (hT : IsSetURS T) : IsSetURS (S ∪ T) := by
 intro j1 j2 l p q
 rw[filter_union,filter_union,card_union_of_disjoint (disjoint_filter_filter hd),
  card_union_of_disjoint (disjoint_filter_filter hd),hS j1 j2 l p q,hT j1 j2 l p q]
private theorem dn {n : ℕ} {S T : Finset (Perm (Fin n))} (d9 : T ⊆ S)
  (hS : IsSetURS S) (hT : IsSetURS T) : IsSetURS (S \ T) := by
 intro j1 j2 e6 p q
 have hpart:∀P:Perm (Fin n)→Prop,[DecidablePred P] →
   (S.filter P).card=((S\T).filter P).card+(T.filter P).card:=fun P _=>by
  rw[←card_union_of_disjoint
   (disjoint_filter_filter disjoint_sdiff_self_left),←filter_union,sdiff_union_of_subset d9]
 have l:=hpart (fun g=>g j1=p∧g j2=q);have o:=hpart (fun g=>g j1=q∧g j2=p)
 have Y:=hS j1 j2 e6 p q;have Z:=hT j1 j2 e6 p q;omega
private theorem dv {n : ℕ} (S : Finset (Perm (Fin n))) : IsSetURS S ↔ IsSetURS (univ \ S) := by
 constructor
 · intro hS;exact dn (subset_univ S) (dB n) hS
 · intro hC
   have heq:univ\(univ\S)=S:=by ext g;simp only[Finset.mem_sdiff,mem_univ,true_and,not_not]
   rw[←heq];exact dn (subset_univ _) (dB n) hC
private theorem bY {n : ℕ} {l : Type*} (I : Finset l) (F : l → Finset (Perm (Fin n)))
  (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j))
  (hF : ∀ i ∈ I, IsSetURS (F i)) : IsSetURS (I.biUnion F) := by
 classical
 induction I using Finset.induction_on with
 | empty=>intro _ _ _ _ _;simp only[Finset.biUnion_empty,Finset.filter_empty]
 | @insert a J ha ih =>
  rw[Finset.biUnion_insert]
  refine cT (disjoint_left.mpr fun x Y Z=>by
   rcases mem_biUnion.mp Z with⟨j,hj,o⟩
   exact disjoint_left.mp (hd a (mem_insert_self a J) j
    (mem_insert_of_mem hj) (fun e=>ha (e▸hj))) Y o)
   (hF a (mem_insert_self a J))
   (ih (fun i hi j hj h=>hd i (mem_insert_of_mem hi) j
    (mem_insert_of_mem hj) h) (fun i hi=>hF i (mem_insert_of_mem hi)))
private theorem bG {n : ℕ} (g : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) [DecidablePred (· ∈ H)]
  (e6 : IsGenerouslyTransitive H) :
  IsSetURS ((univ.filter (fun h : Perm (Fin n) => h ∈ H)).map
   ⟨fun h => g * h, mul_right_injective g⟩) := by
 intro j1 j2 _ p q
 by_cases hpq:p=q
 · subst hpq;rfl
 · obtain⟨s,hs,d9,Z⟩:=e6.2 (g⁻¹ p) (g⁻¹ q) (g⁻¹.injective.ne hpq)
   let C:=(univ.filter (fun h:Perm (Fin n)=>h∈H)).map
    ⟨fun h=>g*h,mul_right_injective g⟩
   have hmem:∀x:Perm (Fin n),x∈C↔g⁻¹ * x∈H:=fun x=>by
    simp only[C,Finset.mem_map,mem_filter,mem_univ,true_and,Embedding.coeFn_mk]
    exact⟨fun⟨h,hh,e⟩=>by rw[←e,inv_mul_cancel_left];exact hh,
     fun hx=>⟨g⁻¹ * x,hx,mul_inv_cancel_left g x⟩⟩
   let t:Perm (Fin n):=g*s*g⁻¹
   refine card_bij (fun x _ => t*x) (fun x hx => ?_)
    (fun _ _ _ _ e=>mul_left_cancel e) (fun x hx=>⟨t⁻¹ * x,?_,mul_inv_cancel_left t x⟩)
   · rcases mem_filter.mp hx with⟨Y,l,o⟩
     refine mem_filter.mpr ⟨(hmem _).mpr ?_,?_,?_⟩
     · have heq:g⁻¹ * (t*x)=s*(g⁻¹ * x):=by dsimp only[t];group
       rw[heq];exact H.mul_mem hs ((hmem x).mp Y)
     · change g (s (g.symm (x j1)))=q;rw[l];change g (s (g⁻¹ p))=q;rw[d9];exact g.apply_symm_apply q
     · change g (s (g.symm (x j2)))=p;rw[o];change g (s (g⁻¹ q))=p;rw[Z];exact g.apply_symm_apply p
   · rcases mem_filter.mp hx with⟨Y,l,o⟩
     have hti:t⁻¹ = g*s⁻¹ * g⁻¹:=by dsimp only[t];group
     refine mem_filter.mpr ⟨(hmem _).mpr ?_,?_,?_⟩
     · have heq:g⁻¹ * (t⁻¹ * x)=s⁻¹ * (g⁻¹ * x):=by rw[hti];group
       rw[heq];exact H.mul_mem (H.inv_mem hs) ((hmem x).mp Y)
     · rw[hti];change g (s.symm (g⁻¹ (x j1)))=p
       rw[l,←d9,s.symm_apply_apply];exact g.apply_symm_apply p
     · rw[hti];change g (s.symm (g⁻¹ (x j2)))=q
       rw[o,←Z,s.symm_apply_apply];exact g.apply_symm_apply q
private theorem bJ {n k : ℕ} {A : Fin (k * n) → Fin n → Fin n} (hA : IsSimpleURS n k A) :
  ∃ S : Finset (Perm (Fin n)), S.card = k * n ∧ IsSetURS S := by
 let rowP:Fin (k*n)→Perm (Fin n):=fun i=>ofBijective (A i) (hA.1.1 i)
 have hinj:Injective rowP:=fun l o h=>hA.2 (funext fun j=>congrArg (fun g:Perm (Fin n)=>g j) h)
 let S:Finset (Perm (Fin n)):=univ.map ⟨rowP,hinj⟩;have hcard:S.card=k*n:=by rw[card_map,card_fin]
 have hbiv:∀j1 j2 p q:Fin n,(S.filter (fun g=>g j1=p∧g j2=q)).card=bivariateFreq A j1 j2 p q:=by
  intro j1 j2 p q;simp only[bivariateFreq]
  refine(card_bij (fun i _ => rowP i) (fun i hi => ?_)
   (fun _ _ _ _ h=>hinj h) (fun g hg => ?_)).symm
  · refine mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,mem_univ i,rfl⟩,?_⟩
    exact(mem_filter.mp hi).2
  · rcases mem_filter.mp hg with⟨Z,hp⟩
    rcases Finset.mem_map.mp Z with⟨i,_,rfl⟩
    exact⟨i,mem_filter.mpr ⟨mem_univ i,hp⟩,rfl⟩
 refine⟨S,hcard,fun j1 j2 Y p q => ?_⟩
 rw[hbiv,hbiv];exact hA.1.2.2 j1 j2 Y p q
private theorem bl {n k : ℕ} (hn : 1 ≤ n)
  {A : Fin (k * n) → Fin n → Fin n} (hA : IsSimpleURS n k A) :
  k ≤ (n - 1).factorial := by
 rcases bJ hA with⟨S,l,_⟩
 have hle:S.card≤Fintype.card (Perm (Fin n)):=card_le_univ S
 rw[l,Fintype.card_perm,Fintype.card_fin]at hle
 have hfac:n.factorial=(n-1).factorial*n:=by
  obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw[show 1+m=m+1 from add_comm 1 m,Nat.factorial_succ,show m+1-1=m from by omega,mul_comm]
 rw[hfac]at hle;exact Nat.le_of_mul_le_mul_right hle (by omega)
private theorem bK {n d : ℕ}
  (H : Subgroup (Perm (Fin n))) [DecidablePred (· ∈ H)] (hH : Nat.card H = d)
  (e7 : IsGenerouslyTransitive H) :
  ∃ F : Finset (Finset (Perm (Fin n))),F.card * d = n.factorial ∧
   (∀ C ∈ F, C.card = d ∧ IsSetURS C) ∧
   (∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) ∧
   (∀ g : Perm (Fin n),(univ.filter (fun h : Perm (Fin n) => h ∈ H)).map
    ⟨fun h => g * h, mul_right_injective g⟩ ∈ F) := by
 classical
 let HS:Finset (Perm (Fin n)):=univ.filter (fun h=>h∈H)
 have hHSc:HS.card=d:=by rw[←Fintype.card_subtype,←Nat.card_eq_fintype_card,hH]
 let coset:Perm (Fin n)→Finset (Perm (Fin n)):=fun g=>HS.map ⟨fun h=>g*h,mul_right_injective g⟩
 have hmem:∀g x:Perm (Fin n),x∈coset g↔g⁻¹ * x∈H:=fun g x=>by
  simp only[coset,HS,Finset.mem_map,mem_filter,mem_univ,true_and,Embedding.coeFn_mk]
  exact⟨fun⟨h,hh,e⟩=>by rw[←e,inv_mul_cancel_left];exact hh,
   fun hx=>⟨g⁻¹ * x,hx,mul_inv_cancel_left g x⟩⟩
 let F:Finset (Finset (Perm (Fin n))):=univ.image coset
 have hdisj:∀C1∈F,∀C2∈F,C1≠C2→Disjoint C1 C2:=by
  intro C1 Z C2 q0 e6
  rcases mem_image.mp Z with⟨l,_,rfl⟩
  rcases mem_image.mp q0 with⟨o,_,rfl⟩
  refine disjoint_left.mpr fun x d9 Y=>e6 ?_
  have h12:l⁻¹ * o∈H:=by
   have a:=(hmem l x).mp d9;have b:=H.inv_mem ((hmem o x).mp Y)
   have heq:l⁻¹ * o=(l⁻¹ * x)*(o⁻¹ * x)⁻¹:=by group
   rw[heq];exact H.mul_mem a b
  ext y;rw[hmem,hmem]
  exact⟨fun hy=>by
    have heq:o⁻¹ * y=(l⁻¹ * o)⁻¹ * (l⁻¹ * y):=by group
    rw[heq];exact H.mul_mem (H.inv_mem h12) hy,
   fun hy=>by
    have heq:l⁻¹ * y=(l⁻¹ * o)*(o⁻¹ * y):=by group
    rw[heq];exact H.mul_mem h12 hy⟩
 have hcell:∀C∈F,C.card=d∧IsSetURS C:=by
  intro C hC
  rcases mem_image.mp hC with⟨g,_,rfl⟩
  exact⟨by rw[card_map,hHSc],bG g H e7⟩
 have hcov:F.biUnion id=univ:=by
  ext g;simp only[mem_biUnion,id_eq,mem_univ,iff_true]
  exact⟨coset g,Finset.mem_image_of_mem coset (mem_univ g),
   (hmem g g).mpr (by rw[inv_mul_cancel];exact H.one_mem)⟩
 have htot:F.card*d=n.factorial:=by
  have hc:(F.biUnion id).card=n.factorial:=by rw[hcov,card_univ,Fintype.card_perm,Fintype.card_fin]
  have hcb:(F.biUnion id).card=∑C∈F,C.card:=card_biUnion fun C1 Z C2 q0 h=>hdisj C1 Z C2 q0 h
  rw[hcb,sum_congr rfl (fun C hC=>(hcell C hC).1),sum_const,smul_eq_mul]at hc;exact hc
 exact⟨F,htot,hcell,hdisj,fun g=>Finset.mem_image_of_mem coset (mem_univ g)⟩
private def bZ (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
 toFun i := ⟨i.val, i.val_lt⟩
 invFun x := (x.1 : ZMod n)
 left_inv i := natCast_zmod_val i
 right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.2)
private def ah {n : ℕ} [NeZero n] (p : Bool × ZMod n) : Perm (ZMod n) :=
 if p.1 then
  { toFun := fun i => p.2 - i
    invFun := fun i => p.2 - i
    left_inv := fun i => by ring
    right_inv := fun i => by ring }
 else Equiv.addLeft p.2
private def ak {n : ℕ} [NeZero n] (cyc : ZMod n ≃ Fin n) (p : Bool × ZMod n) : Perm (Fin n) :=
 cyc.symm.trans ((ah p).trans cyc)
private theorem da {n : ℕ} [NeZero n] (hn : 3 ≤ n) : Injective (@ah n _) := by
 have h2ne:(2:ZMod n)≠0:=by
  intro h;have hv:=congrArg ZMod.val h
  rw[val_zero,show(2:ZMod n)=((2:ℕ):ZMod n)from rfl,ZMod.val_natCast_of_lt hn]at hv;omega
 rintro⟨l,a₁⟩ ⟨o,a₂⟩ h
 have h0:=congrArg (fun g:Perm (ZMod n)=>g 0) h;have h1:=congrArg (fun g:Perm (ZMod n)=>g 1) h
 cases l<;>cases o
 · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,add_zero]at h0;rw[h0]
 · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,coe_fn_mk,add_zero,sub_zero]at h0 h1
   rw[h0]at h1;exact absurd (by linear_combination h1) h2ne
 · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,coe_fn_mk,add_zero,sub_zero]at h0 h1
   rw[h0]at h1;exact absurd (by linear_combination -h1) h2ne
 · simp only[ah,↓reduceIte,coe_fn_mk,sub_zero]at h0;rw[h0]
private theorem a6 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : ZMod n ≃ Fin n) : Injective (ak cyc) := by
 intro l o h;refine da hn (Equiv.ext fun i=>cyc.injective ?_)
 have hx:=congrArg (fun g:Perm (Fin n)=>g (cyc i)) h
 simpa only[ak,trans_apply,symm_apply_apply] using hx
private def al {n : ℕ} [NeZero n] (cyc : ZMod n ≃ Fin n) : Subgroup (Perm (Fin n)) where
 carrier := {g | ∃ p : Bool × ZMod n, ak cyc p = g}
 one_mem' := ⟨(false, 0), by
  ext x
  simp only [ak, ah, Bool.false_eq_true, ↓reduceIte, trans_apply,
   Equiv.coe_addLeft, zero_add, apply_symm_apply, Perm.coe_one, id_eq]⟩
 mul_mem' := by
  rintro _ _ ⟨⟨l,a₁⟩,rfl⟩ ⟨⟨o,a₂⟩,rfl⟩
  cases l<;>cases o
  · refine⟨(false,a₁ + a₂),?_⟩
    ext x;simp only[ak,ah,Bool.false_eq_true,↓reduceIte,
     Perm.coe_mul,comp_apply,trans_apply,Equiv.coe_addLeft,symm_apply_apply,add_assoc]
  · refine⟨(true,a₁ + a₂),?_⟩
    ext x;simp only[ak,ah,Bool.false_eq_true,↓reduceIte,
     Perm.coe_mul,comp_apply,trans_apply,Equiv.coe_addLeft,coe_fn_mk,symm_apply_apply]
    exact congrArg (fun z=>(cyc z).1) (by ring)
  · refine⟨(true,a₁ - a₂),?_⟩
    ext x;simp only[ak,ah,Bool.false_eq_true,↓reduceIte,
     Perm.coe_mul,comp_apply,trans_apply,Equiv.coe_addLeft,coe_fn_mk,symm_apply_apply]
    exact congrArg (fun z=>(cyc z).1) (by ring)
  · refine⟨(false,a₁ - a₂),?_⟩
    ext x;simp only[ak,ah,Bool.false_eq_true,↓reduceIte,
     Perm.coe_mul,comp_apply,trans_apply,Equiv.coe_addLeft,coe_fn_mk,symm_apply_apply]
    exact congrArg (fun z=>(cyc z).1) (by ring)
 inv_mem':=by
  rintro _ ⟨⟨b,a⟩,rfl⟩
  cases b
  · refine⟨(false,-a),?_⟩
    apply mul_left_cancel (a:=ak cyc (false,a))
    rw[mul_inv_cancel]
    ext x;simp only[ak,ah,Bool.false_eq_true,↓reduceIte,
     Perm.coe_mul,comp_apply,trans_apply,Equiv.coe_addLeft,
     symm_apply_apply,add_neg_cancel_left,apply_symm_apply,Perm.coe_one,id_eq]
  · refine⟨(true,a),?_⟩
    apply mul_left_cancel (a:=ak cyc (true,a))
    rw[mul_inv_cancel]
    ext x;simp only[ak,ah,↓reduceIte,Perm.coe_mul,comp_apply,trans_apply,coe_fn_mk,symm_apply_apply,
     sub_sub_cancel,apply_symm_apply,Perm.coe_one,id_eq]
private theorem am {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : ZMod n ≃ Fin n) :
  Nat.card (al cyc) = 2 * n ∧ IsGenerouslyTransitive (al cyc) := by
 classical
 have hcard:Nat.card (al cyc)=2*n:=by
  rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
  have heq:univ.filter (fun g=>g∈al cyc)=(univ:Finset (Bool×ZMod n)).map ⟨ak cyc,a6 hn cyc⟩:=by
   ext g;simp only[mem_filter,mem_univ,true_and,Finset.mem_map,Embedding.coeFn_mk]
   rfl
  rw[heq,card_map,card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card]
 have hsw:∀x y:Fin n,∃g∈al cyc,g x=y∧g y=x:=fun x y=>by
  refine⟨ak cyc (true,cyc.symm x+cyc.symm y),⟨(true,cyc.symm x+cyc.symm y),rfl⟩,?_,?_⟩
  · simp only[ak,ah,↓reduceIte,trans_apply,coe_fn_mk,add_sub_cancel_left,apply_symm_apply]
  · simp only[ak,ah,↓reduceIte,trans_apply,coe_fn_mk,add_sub_cancel_right,apply_symm_apply]
 exact⟨hcard,⟨fun x y => let ⟨g,hg,h1,_⟩:=hsw x y;⟨g,hg,h1⟩,fun x y _ => hsw x y⟩⟩
private theorem be {n : ℕ} (hn : 3 ≤ n) : ∃ F : Finset (Finset (Perm (Fin n))),
   F.card = (n - 1).factorial / 2 ∧
   F.card * 2 = (n - 1).factorial ∧
   (∀ C ∈ F, C.card = 2 * n ∧ IsSetURS C) ∧
   (∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) := by
 classical
 let _ : NeZero n:=⟨by omega⟩;let cyc:ZMod n≃Fin n:=bZ n
 rcases am hn cyc with⟨hc,Z⟩
 rcases bK (al cyc) hc Z with⟨F,Y,o,l,_⟩
 have hfac:n.factorial=(n-1).factorial*n:=by
  obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤n from by omega)
  rw[show 1+m=m+1 from add_comm 1 m,Nat.factorial_succ,show m+1-1=m from by omega,mul_comm]
 have h2:F.card*2=(n-1).factorial :=
  Nat.eq_of_mul_eq_mul_right (by omega:0<n) (by rw[mul_assoc,Y,hfac])
 exact⟨F,by omega,h2,o,l⟩
private theorem cM (s : ℕ) : ∃ F : Finset (Finset (Perm (Fin (2 ^ s)))),
   F.card = (2 ^ s - 1).factorial ∧
   (∀ C ∈ F, C.card = 2 ^ s ∧ IsSetURS C) ∧
   (∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) := by
 let V:=Fin s→ZMod 2
 obtain⟨e⟩:Nonempty (V≃Fin (2^s)):=⟨Fintype.equivOfCardEq (by
  simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin])⟩
 have htwo:∀v:V,v+v=0:=fun v=>funext fun t=>by
  change v t+v t=0
  calc v t+v t=2*v t:=(two_mul (v t)).symm
    _ = 0:=by rw[show(2:ZMod 2) = 0 from rfl,zero_mul]
 let tr:V→Perm (Fin (2^s)):=fun v=>e.symm.trans ((Equiv.addLeft v).trans e)
 have o:Injective tr:=fun l v2 h=>by
  have h0:=e.injective (congrArg (fun g:Perm (Fin (2^s))=>g (e 0)) h)
  simpa only[tr,trans_apply,symm_apply_apply,Equiv.coe_addLeft,add_zero]
   using h0
 let E:Subgroup (Perm (Fin (2^s))) :=
  { carrier:={g|∃v : V,tr v=g}
    one_mem':=⟨0,by ext x;simp only[tr,trans_apply,Equiv.coe_addLeft,zero_add,
      apply_symm_apply,Perm.coe_one,id_eq]⟩
    mul_mem':=by
      rintro _ _ ⟨l,rfl⟩ ⟨v2,rfl⟩
      refine⟨l+v2,?_⟩
      ext x;simp only[tr,Perm.coe_mul,comp_apply,trans_apply,
        Equiv.coe_addLeft,symm_apply_apply,add_assoc]
    inv_mem':=by
      rintro _ ⟨v,rfl⟩
      refine⟨v,?_⟩
      apply mul_left_cancel (a:=tr v);rw[mul_inv_cancel]
      ext x;simp only[tr,Perm.coe_mul,comp_apply,trans_apply,
        Equiv.coe_addLeft,symm_apply_apply,←add_assoc,htwo,zero_add,
        apply_symm_apply,Perm.coe_one,id_eq] }
 have hcard:Nat.card E=2^s:=by
  classical
  rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
  have heq:univ.filter (fun g=>g∈E)=(univ:Finset V).map ⟨tr,o⟩:=by
   ext g;simp only[mem_filter,mem_univ,true_and,Finset.mem_map,Embedding.coeFn_mk];rfl
  rw[heq,card_map,card_univ];simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin]
 have hgt:IsGenerouslyTransitive E:=by
  have hsw:∀x y:Fin (2^s),∃g∈E,g x=y∧g y=x:=fun x y=>by
   refine⟨tr (e.symm x+e.symm y),⟨e.symm x+e.symm y,rfl⟩,?_,?_⟩
   · simp only[tr,trans_apply,Equiv.coe_addLeft]
     refine(congrArg e ?_).trans (e.apply_symm_apply y)
     calc e.symm x+e.symm y+e.symm x=(e.symm x+e.symm x)+e.symm y:=by abel
       _ = e.symm y:=by rw[htwo,zero_add]
   · simp only[tr,trans_apply,Equiv.coe_addLeft]
     refine(congrArg e ?_).trans (e.apply_symm_apply x)
     calc e.symm x+e.symm y+e.symm y=e.symm x+(e.symm y+e.symm y):=by abel
       _ = e.symm x:=by rw[htwo,add_zero]
  exact⟨fun x y => let ⟨g,hg,h1,_⟩:=hsw x y;⟨g,hg,h1⟩,fun x y _ => hsw x y⟩
 classical
 rcases bK E hcard hgt with⟨F,d9,Z,Y,_⟩
 have hfac:(2^s).factorial=(2^s-1).factorial*2^s:=by
  obtain⟨m,hm⟩:=Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n:=s))
  rw[hm,show 1+m=m+1 from add_comm 1 m,Nat.factorial_succ,show m+1-1=m from by omega,mul_comm]
 exact⟨F,Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) (d9.trans hfac),Z,Y⟩
private theorem aB {n k₀ : ℕ} {V : Finset (Perm (Fin n))} (e9 : V.card = k₀ * n) (ee : IsSetURS V)
  {F : Finset (Finset (Perm (Fin n)))}
  (Y : ∀ C ∈ F, C.card = 2 * n ∧ IsSetURS C)
  (Z : ∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2)
  {t : ℕ} (ht : t ≤ (F.filter (fun C => Disjoint C V)).card) :
  ∃ W : Finset (Perm (Fin n)), W.card = (k₀ + 2 * t) * n ∧ IsSetURS W := by
 classical
 obtain⟨T,d9,ef⟩:=Finset.exists_subset_card_eq ht
 have hTF:∀C∈T,C∈F∧Disjoint C V:=fun C hC=>mem_filter.mp (d9 hC);let U:=T.biUnion id
 have hdUV:Disjoint V U:=disjoint_left.mpr fun x e6 e7=>by
  rcases mem_biUnion.mp e7 with⟨C,hC,e8⟩
  exact disjoint_left.mp (hTF C hC).2 e8 e6
 have htd:∀C1∈T,∀C2∈T,C1≠C2→Disjoint C1 C2:=fun C1 l C2 o h=>Z C1 (hTF C1 l).1 C2 (hTF C2 o).1 h
 have hUc:U.card=2*t*n:=by
  have hcb:U.card=∑C∈T,C.card:=card_biUnion htd
  rw[hcb,sum_congr rfl (fun C hC=>(Y C (hTF C hC).1).1),sum_const,smul_eq_mul,ef];ring
 have hUS:IsSetURS U:=bY T id htd (fun C hC=>(Y C (hTF C hC).1).2)
 exact⟨V∪U,by rw[card_union_of_disjoint hdUV,e9,hUc];ring,cT hdUV ee hUS⟩
private theorem bL {n : ℕ} (V : Finset (Perm (Fin n))) (F : Finset (Finset (Perm (Fin n))))
  (Y : ∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) :
  F.card - V.card ≤ (F.filter (fun C => Disjoint C V)).card := by
 let hit:=F.filter (fun C=>¬Disjoint C V)
 have hsum:(F.filter (fun C=>Disjoint C V)).card+hit.card=F.card :=
  card_filter_add_card_filter_not (fun C=>Disjoint C V)
 have hhit:hit.card≤V.card:=by
  have hch:∀C∈hit,∃g : Perm (Fin n),g∈C∧g∈V:=fun C hC =>
   Finset.not_disjoint_iff.mp (mem_filter.mp hC).2
  choose f hf using hch
  let pick:Finset (Perm (Fin n))→Perm (Fin n):=fun C=>if h:C∈hit then f C h else 1
  have hpk:∀C (hC:C∈hit),pick C=f C hC:=fun C hC=>dif_pos hC
  refine card_le_card_of_injOn pick (fun C hC=>by rw[hpk C hC];exact(hf C hC).2)
   (fun C1 l C2 o heq => ?_)
  rw[hpk C1 l,hpk C2 o]at heq
  by_contra hne
  have hm1:f C1 l∈C2:=heq▸(hf C2 o).1
  exact disjoint_left.mp (Y C1 (mem_filter.mp l).1 C2 (mem_filter.mp o).1 hne) (hf C1 l).1 hm1
 omega
end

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
  have hcompl:∀n k:ℕ,2≤n→k≤(n-1).factorial →
      (∃A,IsSimpleURS n k A)→∃A,IsSimpleURS n ((n-1).factorial-k) A:=by
    intro n k hn hk ⟨A,hA⟩
    rcases bJ hA with⟨S,hSc,hS⟩
    have hfac:n.factorial=(n-1).factorial*n:=by
      obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤n from by omega)
      rw[show 1+m=m+1 from add_comm 1 m,Nat.factorial_succ,show m+1-1=m from by omega,mul_comm]
    have hcc:(Finset.univ\S).card=((n-1).factorial-k)*n:=by
      rw[Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,
        Fintype.card_perm,Fintype.card_fin,hfac,hSc,Nat.sub_mul]
    exact ar hn hcc ((dv S).mp hS)
  refine⟨fun n k hn ⟨A,hA⟩=>bl hn hA,fun n k hn hk=>⟨hcompl n k hn hk,fun h=>by
      have heq:(n-1).factorial-((n-1).factorial-k)=k:=by omega
      exact heq▸hcompl n ((n-1).factorial-k) hn (by omega) h⟩,
    fun n k hn hk hev=>⟨fun⟨A,hA⟩=>bl hn hA,fun hle => ?_⟩,
    fun s k hk=>⟨fun⟨A,hA⟩=>bl Nat.one_le_two_pow hA,fun hle => ?_⟩⟩
  · have hn3:3≤n:=by
      by_contra hlt
      have : n=1∨n=2:=by omega
      rcases this with rfl|rfl<;>norm_num at hle<;>omega
    rcases be hn3 with⟨F,_,hF2,hcell,hdisj⟩
    obtain⟨t,rfl⟩:=hev
    have ht:t≤(F.filter (fun C=>Disjoint C ∅)).card:=by
      have hall:F.filter (fun C=>Disjoint C ∅)=F :=
        Finset.filter_true_of_mem fun _ _ => Finset.disjoint_empty_right _
      rw[hall];omega
    rcases aB (k₀ := 0) (V := ∅)
      (by simp only[Finset.card_empty,zero_mul])
      (fun _ _ _ _ _=>by simp only[Finset.filter_empty]) hcell hdisj ht with⟨W,hWc,hWS⟩
    rw[zero_add,show 2*t=t+t from two_mul t]at hWc;exact ar (by omega) hWc hWS
  · by_cases hs0:s=0
    · subst hs0
      have hk1:k=1:=by norm_num at hle;omega
      subst hk1;change ∃A : Fin 1→Fin 1→Fin 1,IsSimpleURS 1 1 A
      exact⟨fun _ _ => 0,⟨fun _ => ⟨fun a b _ => Subsingleton.elim a b,
          fun b=>⟨0,Subsingleton.elim _ b⟩⟩,
        fun _ p=>by rw[Subsingleton.elim p 0];rfl,
        fun j₁ j₂ h=>absurd (Subsingleton.elim j₁ j₂) h⟩,
        fun a b _ => Fin.ext (by have:=a.2;have:=b.2;omega)⟩
    · classical
      rcases cM s with⟨F,hFc,hcell,hdisj⟩
      obtain⟨T,hTsub,hTc⟩:=Finset.exists_subset_card_eq (hFc.symm▸hle)
      have htd:∀C₁∈T,∀C₂∈T,C₁ ≠ C₂ → Disjoint C₁ C₂ :=
        fun C₁ h₁ C₂ h₂ h=>hdisj C₁ (hTsub h₁) C₂ (hTsub h₂) h
      have hcard:(T.biUnion id).card=k*2^s:=by
        have hcb:(T.biUnion id).card=∑C∈T,C.card:=Finset.card_biUnion htd
        rw[hcb,Finset.sum_congr rfl (fun C hC=>(hcell C (hTsub hC)).1),
          Finset.sum_const,smul_eq_mul,hTc]
      have hn2:2≤2^s:=le_trans (by norm_num:2≤2^1) (Nat.pow_le_pow_right (by omega) (by omega))
      exact ar hn2 hcard (bY T id htd fun C hC=>(hcell C (hTsub hC)).2)
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem cw {n r : ℕ} {M : Fin (r * (n - 1)) → Perm (Fin n)}
  (hM : IsQBF n r M) {j1 j2 : Fin n} (l : j1 ≠ j2) (p q : Fin n) :
  (if j1 = p ∧ j2 = q then r else 0) + (univ.filter (fun t => M t j1 = p ∧ M t j2 = q)).card =
   (if j1 = q ∧ j2 = p then r else 0) + (univ.filter (fun t => M t j1 = q ∧ M t j2 = p)).card := by
 by_cases hpq:p=q
 · subst hpq;rfl
 · by_cases h1p:j1=p
   · subst h1p
     have h0a:(univ.filter (fun t=>M t j1=j1∧M t j2=q)).card=0 :=
      card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h=>(hM.1 t j1).1 h.1)
     rw[if_neg (fun h:j1=q∧j2=j1=>hpq h.1),h0a,add_zero,zero_add]
     by_cases h2q:j2=q
     · subst h2q
       rw[if_pos ⟨rfl,rfl⟩]
       have heq:univ.filter (fun t=>M t j1=j2∧M t j2=j1)=univ.filter (fun t=>M t j1=j2) :=
        filter_congr fun t _ => ⟨And.left,fun h=>⟨h,by rw[←h,(hM.1 t j1).2]⟩⟩
       rw[heq,hM.2.1 j1 j2 l]
     · rw[if_neg (fun h=>h2q h.2)]
       refine(card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h => ?_)).symm
       exact h2q ((M t).injective (h.2.trans (by rw[←h.1,(hM.1 t j1).2])))
   · rw[if_neg (fun h=>h1p h.1),zero_add]
     by_cases h1q:j1=q
     · subst h1q
       have h0b:(univ.filter (fun t=>M t j1=j1∧M t j2=p)).card=0 :=
        card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h=>(hM.1 t j1).1 h.1)
       rw[h0b,add_zero]
       by_cases h2p:j2=p
       · subst h2p
         rw[if_pos ⟨rfl,rfl⟩]
         have heq:univ.filter (fun t=>M t j1=j2∧M t j2=j1)=univ.filter (fun t=>M t j1=j2) :=
          filter_congr fun t _ => ⟨And.left,fun h=>⟨h,by rw[←h,(hM.1 t j1).2]⟩⟩
         rw[heq,hM.2.1 j1 j2 l]
       · rw[if_neg (fun h=>h2p h.2)]
         exact card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h =>
          h2p ((M t).injective (h.2.trans (by rw[←h.1,(hM.1 t j1).2]))))
     · rw[if_neg (fun h=>h1q h.1),zero_add]
       by_cases h2p:j2=p
       · subst h2p
         have h0a:(univ.filter (fun t=>M t j1=j2∧M t j2=q)).card=0 :=
          card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h =>
           h1q (by rw[←(hM.1 t j1).2,h.1,h.2]))
         have h0b:(univ.filter (fun t=>M t j1=q∧M t j2=j2)).card=0 :=
          card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h=>(hM.1 t j2).1 h.2)
         rw[h0a,h0b]
       · by_cases h2q:j2=q
         · subst h2q
           have h0a:(univ.filter (fun t=>M t j1=p∧M t j2=j2)).card=0 :=
            card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h=>(hM.1 t j2).1 h.2)
           have h0b:(univ.filter (fun t=>M t j1=j2∧M t j2=p)).card=0 :=
            card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h =>
             h1p (by rw[←(hM.1 t j1).2,h.1,h.2]))
           rw[h0a,h0b]
         · have h1:=hM.2.2 j1 p j2 q h1p l h1q (Ne.symm h2p) hpq h2q
           have h2:=hM.2.2 j1 q j2 p h1q l h1p (Ne.symm h2q) (Ne.symm hpq) h2p
           have h3:(univ.filter (fun t=>M t j1=j2∧M t p=q)).card =
             (univ.filter (fun t=>M t j1=j2∧M t q=p)).card :=
            congrArg Finset.card (filter_congr fun t _ => ⟨fun h=>⟨h.1,by rw[←h.2,(hM.1 t p).2]⟩,
             fun h=>⟨h.1,by rw[←h.2,(hM.1 t q).2]⟩⟩)
           exact h1.trans (h3.trans h2.symm)
private theorem cd {α : Type*} (σ : Perm α) : ∀ (k : ℕ) (S : Finset α), S.card = 2 * k →
   (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x ∧ σ (σ x) = x) →
   ∀ (P : Finset (α → α)),(∀ f ∈ P, (∀ x ∈ S, f x ∈ S ∧ f (σ x) = σ (f x)) ∧
     (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) ∧ (∀ x ∉ S, f x = x)) →
    P.card ≤ k.factorial * 2 ^ k
 | 0, S, hSc, _, P, hP => by
  have hemp : S = ∅ := card_eq_zero.mp hSc
  have hsub : P.card ≤ 1 := Finset.card_le_one.mpr fun o q5 Y q6 => funext fun x => by
   have hx : x ∉ S := by rw [hemp]; exact notMem_empty x
   rw[(hP o q5).2.2 x hx,(hP Y q6).2.2 x hx]
  simpa only[Nat.factorial_zero,pow_zero,mul_one] using hsub
 | k+1,S,hSc,q0,P,hP=>by
  classical
  obtain⟨q7,Z⟩:=card_pos.mp (by omega:0<S.card)
  let y0 := σ q7;have hD:y0∈S:=(q0 q7 Z).1
  have hne:y0≠q7:=(q0 q7 Z).2.1;let S':Finset α := (S.erase q7).erase y0
  have hS'c:S'.card=2*k:=by
   have c1:(S.erase q7).card=S.card-1:=card_erase_of_mem Z
   have c2:S'.card=(S.erase q7).card-1:=card_erase_of_mem (mem_erase.mpr ⟨hne,hD⟩);omega
  have hmemS':∀z,z∈S'↔z∈S∧z≠q7∧z≠y0:=fun z=>by simp only[S',mem_erase];tauto
  have q4:∀z∈S',σ z∈S' ∧ σ z≠z ∧ σ (σ z)=z:=fun z hz=>by
   rcases(hmemS' z).mp hz with⟨d9,e8,e7⟩
   refine⟨(hmemS' (σ z)).mpr ⟨(q0 z d9).1,fun e=>e7 ?_,fun e=>e8 (σ.injective e)⟩,(q0 z d9).2⟩
   rw[←(q0 z d9).2.2,e]
  have hfib:∀w∈S,(P.filter (fun f=>f q7=w)).card≤k.factorial*2^k:=by
   intro w hw;have hsw : σ w∈S:=(q0 w hw).1
   have hwne : σ w≠w:=(q0 w hw).2.1;let T':Finset α := (S.erase w).erase (σ w)
   have hT'c:T'.card=2*k:=by
    have c1:(S.erase w).card=S.card-1:=card_erase_of_mem hw
    have c2:T'.card=(S.erase w).card-1:=card_erase_of_mem (mem_erase.mpr ⟨hwne,hsw⟩);omega
   let Fw:=P.filter (fun f=>f q7=w)
   by_cases hFempty:Fw = ∅
   · have h0:Fw.card=0:=card_eq_zero.mpr hFempty;exact h0▸Nat.zero_le _
   · obtain⟨l,eo⟩:=nonempty_iff_ne_empty.mpr hFempty
     rcases mem_filter.mp eo with⟨eh,eF⟩
     rcases hP l eh with⟨ek,e6,_⟩
     have hmap:∀f∈Fw,∀z∈S',f z∈T':=fun f hf z hz=>by
      rcases mem_filter.mp hf with⟨ee,ef⟩
      rcases hP f ee with⟨eg,e9,_⟩
      rcases(hmemS' z).mp hz with⟨d9,e8,e7⟩
      have hfy:f y0 = σ w:=by rw[←ef];exact(eg q7 Z).2
      exact mem_erase.mpr ⟨fun e=>e7 (e9 z d9 y0 hD (e.trans hfy.symm)),
       mem_erase.mpr ⟨fun e=>e8 (e9 z d9 q7 Z (e.trans ef.symm)),(eg z d9).1⟩⟩
     have h7:∀u∈T',∃z∈S',l z=u:=by
      have himg:(S'.image l).card=T'.card:=by
       rw[card_image_of_injOn (fun a ha b hb =>
        e6 a ((hmemS' a).mp ha).1 b ((hmemS' b).mp hb).1),hS'c,hT'c]
      have heq:S'.image l=T':=eq_of_subset_of_card_le
       (Finset.image_subset_iff.mpr (hmap l eo)) (le_of_eq himg.symm)
      intro u hu;exact mem_image.mp (heq.symm▸hu)
     let h9 : α → α:=fun u =>
      if hu:u∈T' then Classical.choose (h7 u hu)else u
     have hinv_mem:∀u∈T',h9 u∈S'∧l (h9 u)=u:=fun u hu=>by
      simp only[h9,hu,↓reduceDIte];exact Classical.choose_spec (h7 u hu)
     let pull:(α → α)→(α → α):=fun f z=>if z∈S' then h9 (f z)else z
     have hpull_inj:Set.InjOn pull Fw:=fun o q5 Y q6 heq=>funext fun z=>by
      by_cases d9:z∈S
      · by_cases e8:z=q7
        · rw[e8,(mem_filter.mp q5).2,(mem_filter.mp q6).2]
        · by_cases e7:z=y0
          · rcases mem_filter.mp q5 with⟨eE,eD⟩
            rcases mem_filter.mp q6 with⟨eC,ew⟩
            rw[e7,((hP o eE).1 q7 Z).2,((hP Y eC).1 q7 Z).2,eD,ew]
          · have hz':z∈S':=(hmemS' z).mpr ⟨d9,e8,e7⟩
            have hz_eq:=congrFun heq z;simp only[pull,hz',↓reduceIte]at hz_eq
            have e1:=(hinv_mem (o z) (hmap o q5 z hz')).2
            have e2:=(hinv_mem (Y z) (hmap Y q6 z hz')).2;rw[←e1,←e2,hz_eq]
      · rw[(hP o (mem_filter.mp q5).1).2.2 z d9,(hP Y (mem_filter.mp q6).1).2.2 z d9]
     rw[←card_image_of_injOn hpull_inj];refine cd σ k S' hS'c q4 (Fw.image pull) ?_
     intro g hg
     rcases mem_image.mp hg with⟨f,hf,rfl⟩
     have ee:=(mem_filter.mp hf).1
     refine⟨fun z hz => ?_,fun a ha b hb et => ?_,fun z hz=>by simp only[pull,hz,↓reduceIte]⟩
     · have hsz : σ z∈S':=(q4 z hz).1
       simp only[pull,hz,hsz,↓reduceIte];have hm1:=hinv_mem (f z) (hmap f hf z hz)
       have hm2:=hinv_mem (f (σ z)) (hmap f hf (σ z) hsz)
       refine⟨hm1.1,e6 _ ((hmemS' _).mp hm2.1).1 _ ((hmemS' _).mp (q4 _ hm1.1).1).1 ?_⟩
       rw[hm2.2,(ek _ ((hmemS' _).mp hm1.1).1).2,hm1.2,((hP f ee).1 z ((hmemS' z).mp hz).1).2]
     · simp only[pull,ha,hb,↓reduceIte]at et
       have e1:=(hinv_mem (f a) (hmap f hf a ha)).2;have e2:=(hinv_mem (f b) (hmap f hf b hb)).2
       exact(hP f ee).2.1 a ((hmemS' a).mp ha).1 b ((hmemS' b).mp hb).1
        (by rw[←e1,←e2,et])
  have hpart:P=S.biUnion (fun w=>P.filter (fun f=>f q7=w)):=by
   ext f;simp only[mem_biUnion,mem_filter]
   exact⟨fun hf=>⟨f q7,((hP f hf).1 q7 Z).1,hf,rfl⟩,fun⟨_,_,hf,_⟩=>hf⟩
  rw[hpart]
  calc (S.biUnion (fun w=>P.filter (fun f=>f q7=w))).card
      ≤ ∑w∈S,(P.filter (fun f=>f q7=w)).card:=Finset.card_biUnion_le
    _ ≤ ∑_w∈S,(k.factorial*2^k):=sum_le_sum hfib
    _ = S.card*(k.factorial*2^k):=by rw[sum_const,smul_eq_mul]
    _ = (k+1).factorial*2^(k+1):=by rw[hSc,Nat.factorial_succ,pow_succ];ring
private theorem dw {m : ℕ} [NeZero (2 * m)] (o : Perm (ZMod (2 * m)))
  (Y : ∀ x : ZMod (2 * m), o x ≠ x ∧ o (o x) = x) :
  (univ.filter (fun β : Perm (ZMod (2 * m)) =>
   ∀ x, β (o x) = o (β x))).card ≤ m.factorial * 2 ^ m := by
 classical
 let Q:=univ.filter (fun β : Perm (ZMod (2*m)) => ∀x,β (o x)=o (β x))
 have hinj:Set.InjOn (fun β : Perm (ZMod (2*m))=>(β : ZMod (2*m)→ZMod (2*m)))
  Q:=fun _ _ _ _ h=>Equiv.ext (congrFun h)
 rw[←card_image_of_injOn hinj]
 refine cd o m univ (by rw[card_univ,ZMod.card]) (fun x _ => ⟨mem_univ _,Y x⟩) _ ?_
 intro f hf
 rcases mem_image.mp hf with⟨β,l,rfl⟩
 exact⟨fun x _ => ⟨mem_univ _,(mem_filter.mp l).2 x⟩,
  fun x _ y _ h => β.injective h,fun x hx=>absurd (mem_univ x) hx⟩
private theorem de {m : ℕ} (hm : 2 ≤ m) [NeZero (2 * m)]
  (σ : Perm (ZMod (2 * m))) (u v : ZMod (2 * m)) (e8 : u ≠ v)
  (d9 : ∀ x : ZMod (2 * m), σ x = x ↔ x = u ∨ x = v)
  (e6 : ∀ x : ZMod (2 * m), σ (σ x) = x) :
  (univ.filter (fun β : Perm (ZMod (2 * m)) =>
   ∀ x, β (σ x) = σ (β x))).card ≤ (m - 1).factorial * 2 ^ m := by
 classical
 let Q:=univ.filter (fun β : Perm (ZMod (2*m)) => ∀x,β (σ x) = σ (β x))
 let S:Finset (ZMod (2*m)):=(univ.erase u).erase v
 have hSc:S.card=2*(m-1):=by
  rw[card_erase_of_mem (mem_erase.mpr ⟨e8.symm,mem_univ v⟩),
   card_erase_of_mem (mem_univ u),card_univ,ZMod.card]
  omega
 have hmemS:∀x,x∈S↔x≠u∧x≠v:=fun x=>by
  simp only[S,mem_erase,mem_univ,and_true]
  exact⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩
 have h7:∀β∈Q,β u=u ∨ β u=v:=fun β l=>(d9 (β u)).mp (by
  rw[←(mem_filter.mp l).2 u,(d9 u).mpr (Or.inl rfl)])
 have hfib:∀w:ZMod (2*m),w=u∨w=v→(Q.filter (fun β => β u=w)).card≤(m-1).factorial*2^(m-1):=by
  intro w hw;let Qw:=Q.filter (fun β => β u=w)
  let restr:Perm (ZMod (2*m))→(ZMod (2*m)→ZMod (2*m)):=fun β x=>if x∈S then β x else x
  have hmapS:∀β∈Q,∀x∈S,β x∈S:=fun β l x hx=>by
   by_contra hnot
   have hfx : σ (β x) = β x:=(d9 (β x)).mpr (by
    rw[hmemS]at hnot;by_cases h1 : β x=u
    · exact Or.inl h1
    · exact Or.inr (Classical.not_not.mp fun h2=>hnot ⟨h1,h2⟩))
   rw[←(mem_filter.mp l).2 x]at hfx
   rcases(d9 x).mp (β.injective hfx)with hxu|hxv
   · exact((hmemS x).mp hx).1 hxu
   · exact((hmemS x).mp hx).2 hxv
  have hfv:∀β∈Qw,β v=(if w=u then v else u):=fun β l=>by
   rcases mem_filter.mp l with⟨e7,o⟩
   have hvb : β v=u ∨ β v=v:=(d9 (β v)).mp (by
    rw[←(mem_filter.mp e7).2 v,(d9 v).mpr (Or.inr rfl)])
   have hne' : β v≠w:=fun e=>e8 (β.injective (o.trans e.symm))
   rcases hw with rfl|rfl
   · rw[if_pos rfl];exact hvb.resolve_left hne'
   · rw[if_neg e8.symm];exact hvb.resolve_right hne'
  have hinj:Set.InjOn restr Qw:=fun q0 Y q4 Z heq=>Equiv.ext fun x=>by
   by_cases hxu:x=u
   · rw[hxu,(mem_filter.mp Y).2,(mem_filter.mp Z).2]
   · by_cases hxv:x=v
     · rw[hxv,hfv q0 Y,hfv q4 Z]
     · have hxS:x∈S:=(hmemS x).mpr ⟨hxu,hxv⟩
       have hx:=congrFun heq x;simpa only[restr,hxS,↓reduceIte] using hx
  rw[←card_image_of_injOn hinj];refine cd σ (m-1) S hSc (fun x hx => ?_) (Qw.image restr) ?_
  · have hne_x : σ x≠x:=fun e=>by
      rcases(d9 x).mp e with hxu|hxv
      · exact((hmemS x).mp hx).1 hxu
      · exact((hmemS x).mp hx).2 hxv
    refine⟨(hmemS (σ x)).mpr ⟨fun e=>((hmemS x).mp hx).1 ?_,
     fun e=>((hmemS x).mp hx).2 ?_⟩,hne_x,e6 x⟩
    · rw[←e6 x,e,(d9 u).mpr (Or.inl rfl)]
    · rw[←e6 x,e,(d9 v).mpr (Or.inr rfl)]
  · intro f hf
    rcases mem_image.mp hf with⟨β,l,rfl⟩
    have e7:=(mem_filter.mp l).1
    refine⟨fun x hx => ?_,fun x hx y hy h => ?_,fun x hx=>by simp only[restr,hx,↓reduceIte]⟩
    · have hsx : σ x∈S:=by
        refine(hmemS (σ x)).mpr ⟨fun e=>((hmemS x).mp hx).1 ?_,fun e=>((hmemS x).mp hx).2 ?_⟩
        · rw[←e6 x,e,(d9 u).mpr (Or.inl rfl)]
        · rw[←e6 x,e,(d9 v).mpr (Or.inr rfl)]
      simp only[restr,hx,hsx,↓reduceIte]
      exact⟨hmapS β e7 x hx,(mem_filter.mp e7).2 x⟩
    · simp only[restr,hx,hy,↓reduceIte]at h;exact β.injective h
 have hpart:Q=Q.filter (fun β => β u=u)∪Q.filter (fun β => β u=v):=by
  ext β
  simp only[mem_union,mem_filter]
  exact⟨fun h=>(h7 β h).elim (fun e=>Or.inl ⟨h,e⟩) (fun e=>Or.inr ⟨h,e⟩),
   fun h=>h.elim And.left And.left⟩
 calc Q.card≤(Q.filter (fun β => β u=u)).card+(Q.filter (fun β => β u=v)).card:=by
       have hc:Q.card=(Q.filter (fun β => β u=u)∪Q.filter (fun β => β u=v)).card :=
         congrArg Finset.card hpart
       rw[hc];exact Finset.card_union_le _ _
   _ ≤ (m-1).factorial*2^(m-1)+(m-1).factorial*2^(m-1) :=
       Nat.add_le_add (hfib u (Or.inl rfl)) (hfib v (Or.inr rfl))
   _ = (m-1).factorial*2^m:=by
       have hp:2^m=2^(m-1)*2:=by
         conv_lhs=>rw[show m=(m-1)+1 from by omega]
         exact pow_succ 2 (m-1)
       rw[hp];ring
private theorem dx {m : ℕ} (hm : 3 ≤ m) [NeZero (2 * m)] (a : ZMod (2 * m))
  (e6 : a ≠ 0) (d9 : a + a ≠ 0) :
  (univ.filter (fun β : Perm (ZMod (2 * m)) =>
   ∀ x, β (a + x) = a + β x)).card ≤ (2 * m) ^ (2 * m / 3) := by
 classical
 let d:ℕ:=Nat.gcd a.val (2*m)
 have hd_pos:1≤d:=Nat.pos_of_ne_zero fun h=>by have:=(Nat.gcd_eq_zero_iff.mp h).2;omega
 have hd_dvd:d∣2*m:=Nat.gcd_dvd_right a.val (2*m)
 have hd_dvd_a:d∣a.val:=Nat.gcd_dvd_left a.val (2*m);have hav_lt:a.val<2*m:=a.val_lt
 have hav_pos:1≤a.val:=Nat.pos_of_ne_zero fun h=>e6 (by
  rw[←natCast_zmod_val a,h,Nat.cast_zero])
 have hav_ne:a.val≠m:=fun h=>d9 (by
  rw[←natCast_zmod_val a,h,←Nat.cast_add,show m+m=2*m from by omega,natCast_self])
 have hd_le:d≤2*m/3:=by
  obtain⟨k,hk⟩:=hd_dvd
  have hk3:3≤k:=by
   by_contra hlt
   have : k=0∨k=1∨k=2:=by omega
   rcases this with rfl|rfl|rfl
   · omega
   · rw[mul_one]at hk;have:=Nat.le_of_dvd hav_pos hd_dvd_a;omega
   · have hdm:d=m:=by omega
     rw[hdm]at hd_dvd_a
     obtain⟨c,hc⟩:=hd_dvd_a
     have hc1:c=1:=by
      by_cases h0:c=0
      · rw[h0,mul_zero]at hc;omega
      · by_cases h1:c=1
        · exact h1
        · have : m*2≤m*c:=Nat.mul_le_mul_left m (by omega);omega
     rw[hc1,mul_one]at hc;exact hav_ne hc
  have : d*3≤2*m:=by
   calc d*3≤d*k:=Nat.mul_le_mul_left d hk3
     _ = 2*m:=hk.symm
  omega
 have hshift_int:∀(β : Perm (ZMod (2*m))),(∀x,β (a+x)=a + β x) →
   ∀(z:ℤ) (x:ZMod (2*m)),β (z • a+x)=z • a + β x:=by
  intro β l
  have hnat:∀(t:ℕ) (x:ZMod (2*m)),β ((t:ℕ) • a+x)=(t:ℕ) • a + β x:=by
   intro t;induction t with
   | zero=>intro x;simp only[zero_nsmul,zero_add]
   | succ t ih =>
    intro x;rw[succ_nsmul,add_comm ((t:ℕ) • a) a,add_assoc,l,ih,←add_assoc]
  intro z x
  cases z with
  | ofNat t=>simpa only[Int.ofNat_eq_natCast,natCast_zsmul] using hnat t x
  | negSucc t =>
   have h1:=hnat (t+1) (Int.negSucc t • a+x)
   have hcan:∀y:ZMod (2*m),((t+1:ℕ):ℤ) • a+(Int.negSucc t • a+y)=y :=
    fun y=>by rw[←add_assoc,←add_zsmul,
     show((t+1:ℕ):ℤ)+Int.negSucc t=0 from by omega,zero_zsmul,zero_add]
   have h1' : β x=((t+1:ℕ):ℤ) • a + β (Int.negSucc t • a+x):=by
    have h0 : β (((t+1:ℕ):ℤ) • a+(Int.negSucc t • a+x)) =
      ((t+1:ℕ):ℤ) • a + β (Int.negSucc t • a+x):=by
     simpa only[natCast_zsmul] using h1
    rwa[hcan x]at h0
   rw[h1',←add_assoc,←add_zsmul,show Int.negSucc t+((t+1:ℕ):ℤ)=0 from by omega,zero_zsmul,zero_add]
 have hd_eq:((d:ℕ):ZMod (2*m))=(Nat.gcdA a.val (2*m)) • a:=by
  have hbez:(d:ℤ)=a.val*Nat.gcdA a.val (2*m) +
   (2*m:ℕ)*Nat.gcdB a.val (2*m):=Nat.gcd_eq_gcd_ab a.val (2*m)
  have hcast:=congrArg (fun z:ℤ=>(z:ZMod (2*m))) hbez
  simp only[Int.cast_natCast,Int.cast_add,Int.cast_mul,natCast_zmod_val,
   natCast_self,zero_mul,add_zero]at hcast
  rw[hcast,zsmul_eq_mul];ring
 let Q:=univ.filter (fun β : Perm (ZMod (2*m)) => ∀x,β (a+x)=a + β x)
 let evalD:Perm (ZMod (2*m))→Fin d→ZMod (2*m):=fun β j => β (j.1:ZMod (2*m))
 have hinj:Set.InjOn evalD Q:=fun Z o q0 Y heq=>Equiv.ext fun x=>by
  let r:ℕ:=x.val % d;let q:ℕ:=x.val/d;have hr:r<d:=Nat.mod_lt x.val hd_pos
  have hx:x=((q:ℤ)*Nat.gcdA a.val (2*m)) • a+(r:ZMod (2*m)):=by
   conv_lhs=>rw[←natCast_zmod_val x,show x.val=d*q+r from
    (Nat.div_add_mod x.val d).symm]
   rw[Nat.cast_add,Nat.cast_mul,hd_eq,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast];ring
  rw[hx,hshift_int Z (mem_filter.mp o).2,hshift_int q0 (mem_filter.mp Y).2]
  exact congrArg _ (congrFun heq ⟨r,hr⟩)
 calc Q.card≤Fintype.card (Fin d→ZMod (2*m)):=(card_image_of_injOn hinj).symm▸card_le_univ _
   _ = (2*m)^d:=by rw[Fintype.card_fun,ZMod.card,Fintype.card_fin]
   _ ≤ (2*m)^(2*m/3):=Nat.pow_le_pow_right (by omega) hd_le
private theorem dy (m : ℕ) (hm : 6 ≤ m) :
  (2 * m - 2) * (2 * m) ^ (2 * m / 3) ≤ (m + 1) * (m.factorial * 2 ^ m) := by
 by_cases hm6:m=6
 · subst hm6;norm_num[Nat.factorial]
 · have hpow8:∀u:ℕ,7≤u→(u+3)^(2*u/3)≤8*u^(2*u/3):=by
     intro u hu
     have hreal:(((u+3:ℕ):ℝ)^(2*u/3))≤(8:ℝ)*((u:ℝ)^(2*u/3)):=by
      have hu_pos:(0:ℝ)<(u:ℝ):=Nat.cast_pos.mpr (by omega)
      have hstep:((u+3:ℕ):ℝ)/(u:ℝ)≤Real.exp (3/(u:ℝ)):=by
       rw[Nat.cast_add,Nat.cast_ofNat,add_div,div_self (ne_of_gt hu_pos),add_comm]
       exact add_one_le_exp _
      have hdiv:(((u+3:ℕ):ℝ)/(u:ℝ))^(2*u/3)≤(8:ℝ):=by
       calc (((u+3:ℕ):ℝ)/(u:ℝ))^(2*u/3)
           ≤ (Real.exp (3/(u:ℝ)))^(2*u/3) :=
             pow_le_pow_left₀ (by exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hu_pos))
               hstep _
         _ = Real.exp (((2*u/3:ℕ):ℝ)*(3/(u:ℝ))):=(Real.exp_nat_mul _ _).symm
         _ ≤ Real.exp 2:=exp_le_exp.mpr (by
             have hk:((2*u/3:ℕ):ℝ)*3≤2*(u:ℝ):=by
               exact_mod_cast (show(2*u/3)*3≤2*u from Nat.div_mul_le_self _ 3)
             rw[←mul_div_assoc,div_le_iff₀ hu_pos];linarith only[hk])
         _ ≤ 8:=by
             have h16:Real.exp (1/16:ℝ)≤(16/15:ℝ):=by
               have hm:(15/16:ℝ)≤Real.exp (-(1/16:ℝ)) :=
                 le_trans (by norm_num) (add_one_le_exp (-(1/16:ℝ)))
               rw[Real.exp_neg]at hm
               have hp:=mul_le_mul_of_nonneg_left hm (le_of_lt (exp_pos (1/16:ℝ)))
               rw[mul_inv_cancel₀ (ne_of_gt (exp_pos _))]at hp;linarith only[hp]
             calc Real.exp 2=(Real.exp (1/16:ℝ))^32:=by
                   rw[←Real.exp_nat_mul];norm_num
               _ ≤ (16/15:ℝ)^32:=pow_le_pow_left₀ (le_of_lt (exp_pos _)) h16 32
               _ ≤ 8:=by norm_num
      rw[div_pow,div_le_iff₀ (pow_pos hu_pos _)]at hdiv;exact hdiv
     exact_mod_cast hreal
   have hcore:∀u:ℕ,7≤u→2*(2*u)^(2*u/3)≤u.factorial*2^u:=by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
     intro hu
     by_cases hu9:u≤9
     · have : u=7∨u=8∨u=9:=by omega
       rcases this with rfl|rfl|rfl<;>norm_num[Nat.factorial]
     · set v:=u-3
       have hv:7≤v:=by omega
       have huv:u=v+3:=by omega
       have hk:2*(v+3)/3=2*v/3+2:=by omega
       set k:=2*v/3;have hih:=ih v (by omega) hv;have hp8:(v+3)^k≤8*v^k:=hpow8 v hv
       have hpoly:4*(v+3)^2≤(v+1)*(v+2)*(v+3):=by
        have h1:4*(v+3)≤(v+1)*(v+2):=by nlinarith only[hv]
        calc 4*(v+3)^2=(4*(v+3))*(v+3):=by ring
          _ ≤ ((v+1)*(v+2))*(v+3):=Nat.mul_le_mul_right _ h1
       have hfac:(v+3).factorial*2^(v+3)=8*((v+1)*(v+2)*(v+3))*(v.factorial*2^v):=by
        simp only[Nat.factorial_succ,pow_succ];ring
       rw[huv,hk,hfac]
       calc 2*(2*(v+3))^(k+2)
           = 4*(v+3)^2*((v+3)^k*(2*2^k)):=by rw[pow_add,mul_pow,mul_pow];ring
         _ ≤ 4*(v+3)^2*((8*v^k)*(2*2^k)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp8)
         _ = 8*(4*(v+3)^2)*(2*(2*v)^k):=by rw[mul_pow];ring
         _ ≤ 8*((v+1)*(v+2)*(v+3))*(v.factorial*2^v) :=
             Nat.mul_le_mul (Nat.mul_le_mul_left 8 hpoly) hih
   calc (2*m-2)*(2*m)^(2*m/3)
       ≤ (m+1)*(2*(2*m)^(2*m/3)):=by rw[←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
     _ ≤ (m+1)*(m.factorial*2^m):=Nat.mul_le_mul_left _ (hcore m (by omega))
private theorem dE {m : ℕ} (hm : 6 ≤ m) [NeZero (2 * m)] (h : Perm (Fin (2 * m)))
  [DecidablePred (fun cyc : ZMod (2 * m) ≃ Fin (2 * m) => h ∈ al cyc)] (e9 : h ≠ 1) :
  (univ.filter (fun cyc : ZMod (2 * m) ≃ Fin (2 * m) =>
   h ∈ al cyc)).card ≤ (m + 1) * (m.factorial * 2 ^ m) := by
 classical
 let n:=2*m;let matchS:Bool×ZMod n→Finset (ZMod n≃Fin n):=fun p=>univ.filter (fun cyc=>ak cyc p=h)
 have hcent:∀p:Bool×ZMod n,(matchS p).card≤(univ.filter (fun β : Perm (ZMod n) =>
    ∀x,β (ah p x)=ah p (β x))).card:=by
  intro p
  by_cases hemp:matchS p = ∅
  · rw[hemp,card_empty];exact Nat.zero_le _
  · obtain⟨l,q4⟩:=nonempty_iff_ne_empty.mpr hemp
    have h7:ak l p=h:=(mem_filter.mp q4).2
    refine card_le_card_of_injOn (fun c=>c.trans l.symm) (fun c hc => ?_)
     (fun o _ Y _ heq=>Equiv.ext fun x=>l.symm.injective
      (congrArg (fun β : Perm (ZMod n) => β x) heq))
    have hce:ak c p=h:=(mem_filter.mp hc).2;refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
    have h1:h (c x)=c (ah p x):=by rw[←hce];simp only[ak,trans_apply,symm_apply_apply]
    have h2:h (l (l.symm (c x)))=l (ah p (l.symm (c x))):=by
     rw[←h7];simp only[ak,trans_apply,symm_apply_apply]
    rw[l.apply_symm_apply,h1]at h2
    exact l.injective (by simpa only[trans_apply,apply_symm_apply] using h2)
 let nonId:Finset (Bool×ZMod n):=univ.erase (false,0)
 have hcov:univ.filter (fun cyc:ZMod n≃Fin n=>h∈al cyc)⊆nonId.biUnion matchS:=by
  intro cyc ee
  rcases(mem_filter.mp ee).2 with⟨p,hp⟩
  have hpne:p≠(false,0):=fun e=>e9 (by
   rw[←hp,e];ext x
   simp only[ak,ah,Bool.false_eq_true,↓reduceIte,trans_apply,
    Equiv.coe_addLeft,zero_add,apply_symm_apply,Perm.coe_one,id_eq])
  exact mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hpne,mem_univ p⟩,mem_filter.mpr ⟨mem_univ cyc,hp⟩⟩
 have hsq:∀cyc p,ak cyc p=h→((h*h=1)↔(ah p*ah p=1)):=by
  intro cyc p hp;rw[←hp]
  constructor
  · intro h1;ext x;apply cyc.injective
    have hx:=congrArg (fun g:Perm (Fin n)=>g (cyc x)) h1
    simpa only[ak,Perm.coe_mul,comp_apply,trans_apply,symm_apply_apply,Perm.coe_one,id_eq] using hx
  · intro h1;ext x
    have hx:=congrArg (fun g:Perm (ZMod n)=>(cyc (g (cyc.symm x))).1) h1
    simpa only[ak,Perm.coe_mul,comp_apply,trans_apply,
     symm_apply_apply,apply_symm_apply,Perm.coe_one,id_eq] using hx
 have hfp:∀cyc p,ak cyc p=h→((∃x,h x=x)↔(∃i,ah p i=i)):=by
  intro cyc p hp;rw[←hp]
  exact⟨fun⟨x,hx⟩=>⟨cyc.symm x,cyc.injective (by
    simpa only[ak,trans_apply,apply_symm_apply] using hx)⟩,
   fun⟨i,hi⟩=>⟨cyc i,by
    simp only[ak,trans_apply,symm_apply_apply,hi]⟩⟩
 have hm_zmod:((m:ℕ):ZMod n)≠0∧((m:ℕ):ZMod n)+(m:ℕ)=0:=by
  refine⟨fun e => ?_,by
   rw[←Nat.cast_add,show m+m=2*m from by omega];exact natCast_self (2*m)⟩
  have hv:=congrArg ZMod.val e;rw[val_zero,ZMod.val_natCast_of_lt (by omega:m<n)]at hv;omega
 have h2z_eq:∀a:ZMod n,a+a=0↔a=0∨a=(m:ZMod n):=fun a=>by
  constructor
  · intro ha
    have hv:(a.val+a.val) % (2*m)=0:=by
     have:=congrArg ZMod.val ha
     rwa[val_add,val_zero]at this
    have hlt:a.val<2*m:=a.val_lt
    have : a.val=0∨a.val=m:=by
     by_cases hle:a.val<m
     · rw[Nat.mod_eq_of_lt (by omega)]at hv;omega
     · have he:a.val+a.val=2*m+2*(a.val-m):=by omega
       rw[he,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]at hv;omega
    rcases this with h0|hm'
    · left;rw[←natCast_zmod_val a,h0,Nat.cast_zero]
    · right;rw[←natCast_zmod_val a,hm']
  · rintro(rfl|rfl)
    · exact add_zero 0
    · exact hm_zmod.2
 have hrefl_fix:∀a:ZMod n,(∃i : ZMod n,a-i=i)↔Even a.val:=fun a=>by
  constructor
  · rintro⟨i,hi⟩
    have h2i:a=i+i:=eq_add_of_sub_eq hi;have hv:a.val=(i.val+i.val) % (2*m):=by rw[h2i,val_add]
    have hlt:i.val<2*m:=i.val_lt;dsimp only[n]at hlt
    by_cases hle:i.val<m
    · rw[hv,Nat.mod_eq_of_lt (by omega)];exact⟨i.val,rfl⟩
    · have he:i.val+i.val=2*m+2*(i.val-m):=by omega
      rw[hv,he,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      exact⟨i.val-m,by omega⟩
  · rintro⟨c,hc⟩
    refine⟨(c:ZMod n),sub_eq_of_eq_add ?_⟩
    rw[←Nat.cast_add,←hc,natCast_zmod_val]
 calc (univ.filter (fun cyc:ZMod n≃Fin n=>h∈al cyc)).card
     ≤ (nonId.biUnion matchS).card:=card_le_card hcov
   _ ≤ ∑p∈nonId,(matchS p).card:=Finset.card_biUnion_le
   _ ≤ (m+1)*(m.factorial*2^m):=by
     by_cases hinv:h*h=1
     · by_cases hex:∃x,h x=x
       · let A:Finset (Bool×ZMod n):=nonId.filter (fun p=>p.1=true∧Even p.2.val)
         have hzero:∀p∈nonId,p ∉ A→(matchS p).card=0:=fun p hp d9=>by
           refine card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun cyc _ hc => ?_)
           rcases(hfp cyc p hc).mp hex with⟨i,hi⟩
           rcases p with⟨b,a⟩
           cases b
           · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft]at hi
             have e6:a=0:=add_right_cancel (hi.trans (zero_add i).symm)
             exact(mem_erase.mp hp).1 (by rw[e6])
           · simp only[ah,↓reduceIte,coe_fn_mk]at hi
             exact d9 (mem_filter.mpr ⟨hp,rfl,(hrefl_fix a).mp ⟨i,hi⟩⟩)
         have hAc:A.card=m:=by
           rw[←card_fin m]
           refine card_bij (fun p _ => (⟨p.2.val/2,by
               have hlt:p.2.val<2*m:=p.2.val_lt;omega⟩:Fin m))
             (fun _ _ => mem_univ _)
             (fun q9 q7 qa q8 heq => ?_)
             (fun j _ => ⟨(true,((2*j.1:ℕ):ZMod n)),?_,?_⟩)
           · rcases mem_filter.mp q7 with⟨_,Z,⟨o,q5⟩⟩
             rcases mem_filter.mp q8 with⟨_,q0,⟨Y,q6⟩⟩
             have hv:q9.2.val=qa.2.val:=by have:=congrArg Fin.val heq;dsimp only at this;omega
             exact Prod.ext (Z.trans q0.symm) (val_injective n hv)
           · have hv:(((2*j.1:ℕ):ZMod n)).val=2*j.1:=ZMod.val_natCast_of_lt (by omega)
             exact mem_filter.mpr ⟨mem_erase.mpr ⟨by simp,mem_univ _⟩,
               rfl,⟨j.1,by rw[hv,two_mul]⟩⟩
           · ext;dsimp only
             rw[ZMod.val_natCast_of_lt (by omega)];omega
         have hleA:∀p∈A,(matchS p).card≤(m-1).factorial*2^m:=fun p hp=>by
           rcases p with⟨b,a⟩
           rcases(mem_filter.mp hp).2 with⟨rfl,⟨c,hc⟩⟩
           let u:ZMod n:=(c:ZMod n);let v:ZMod n:=u+(m:ZMod n)
           refine(hcent (true,a)).trans
             (de (by omega) (ah (true,a)) u v
               (fun e=>hm_zmod.1 (add_left_cancel (e.symm.trans (add_zero u).symm)))
               (fun x => ?_) (fun x=>by
                 simp only[ah,↓reduceIte,coe_fn_mk,sub_sub_cancel]))
           simp only[ah,↓reduceIte,coe_fn_mk]
           have ha_u:a=u+u:=by dsimp only[u];rw[←Nat.cast_add,←hc,natCast_zmod_val]
           constructor
           · intro hx
             have hdiff:(x-u)+(x-u)=0:=by
               have:=eq_add_of_sub_eq hx;rw[ha_u]at this;linear_combination -this
             rcases(h2z_eq (x-u)).mp hdiff with h0|hm'
             · exact Or.inl (sub_eq_zero.mp h0)
             · exact Or.inr (by dsimp only[v];linear_combination hm')
           · rintro(rfl|rfl)
             · rw[ha_u,add_sub_cancel_right]
             · dsimp only[v];rw[ha_u]
               calc u+u-(u+(m:ZMod n))
                   = u+(m:ZMod n)-((m:ZMod n)+(m:ZMod n)):=by ring
                 _ = u+(m:ZMod n):=by rw[hm_zmod.2,sub_zero]
         rw[←Finset.sum_subset (filter_subset _ nonId) hzero]
         calc ∑p∈A,(matchS p).card≤∑_p∈A,((m-1).factorial*2^m):=sum_le_sum hleA
           _ = m*((m-1).factorial*2^m):=by rw[sum_const,smul_eq_mul,hAc]
           _ = m.factorial*2^m:=by
               rw[←mul_assoc,show m*(m-1).factorial=m.factorial from by
                 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤m from by omega)
                 rw[show 1+t=t+1 from add_comm 1 t,Nat.factorial_succ,show t+1-1=t from by omega]]
           _ ≤ (m+1)*(m.factorial*2^m):=Nat.le_mul_of_pos_left _ (by omega)
       · let A:Finset (Bool×ZMod n) :=
           insert (false,(m:ZMod n)) (nonId.filter (fun p=>p.1=true∧Odd p.2.val))
         have hsubA:A⊆nonId:=Finset.insert_subset
           (mem_erase.mpr ⟨fun e=>hm_zmod.1 (Prod.mk.inj e).2,mem_univ _⟩)
           (filter_subset _ nonId)
         have hzero:∀p∈nonId,p ∉ A→(matchS p).card=0:=fun p hp d9=>by
           refine card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun cyc _ hc => ?_)
           have hsq':=(hsq cyc p hc).mp hinv
           have hnofp:¬∃i,ah p i=i:=fun k=>hex ((hfp cyc p hc).mpr k)
           rcases p with⟨b,a⟩
           cases b
           · have h0:=congrArg (fun g:Perm (ZMod n)=>g 0) hsq'
             simp only[ah,Bool.false_eq_true,↓reduceIte,Perm.coe_mul,
               comp_apply,Equiv.coe_addLeft,add_zero,Perm.coe_one,id_eq]at h0
             rcases(h2z_eq a).mp h0 with rfl|rfl
             · exact(mem_erase.mp hp).1 rfl
             · exact d9 (mem_insert_self _ _)
           · have e8:Odd a.val:=Nat.not_even_iff_odd.mp fun ef =>
               hnofp (by
                 rcases(hrefl_fix a).mpr ef with⟨i,hi⟩
                 exact⟨i,by simp only[ah,↓reduceIte,coe_fn_mk,hi]⟩)
             exact d9 (mem_insert_of_mem (mem_filter.mpr ⟨hp,rfl,e8⟩))
         have hAc:A.card=m+1:=by
           rw[card_insert_of_notMem (by simp only[mem_filter,
             Bool.false_eq_true,false_and,and_false,not_false_eq_true]),←card_fin m]
           refine congrArg (· + 1) (card_bij (fun p _ => (⟨p.2.val/2,by
               have hlt:p.2.val<2*m:=p.2.val_lt;omega⟩:Fin m))
             (fun _ _ => mem_univ _)
             (fun q9 q7 qa q8 heq => ?_)
             (fun j _ => ⟨(true,((2*j.1+1:ℕ):ZMod n)),?_,?_⟩))
           · rcases mem_filter.mp q7 with⟨_,Z,⟨o,q5⟩⟩
             rcases mem_filter.mp q8 with⟨_,q0,⟨Y,q6⟩⟩
             have hv:q9.2.val=qa.2.val:=by have:=congrArg Fin.val heq;dsimp only at this;omega
             exact Prod.ext (Z.trans q0.symm) (val_injective n hv)
           · have hv:(((2*j.1+1:ℕ):ZMod n)).val=2*j.1+1:=ZMod.val_natCast_of_lt (by omega)
             exact mem_filter.mpr ⟨mem_erase.mpr ⟨by simp,mem_univ _⟩,
               rfl,⟨j.1,hv⟩⟩
           · ext;dsimp only;rw[ZMod.val_natCast_of_lt (by omega)];omega
         have hleA:∀p∈A,(matchS p).card≤m.factorial*2^m:=fun p hp=>by
           refine(hcent p).trans (dw (ah p) fun x => ?_)
           rcases mem_insert.mp hp with rfl|hp'
           · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft]
             exact⟨fun e=>hm_zmod.1 (add_right_cancel (e.trans (zero_add x).symm)),
               by rw[←add_assoc,hm_zmod.2,zero_add]⟩
           · rcases p with⟨b,a⟩
             rcases(mem_filter.mp hp').2 with⟨rfl,e8⟩
             simp only[ah,↓reduceIte,coe_fn_mk,sub_sub_cancel,and_true]
             exact fun e=>(Nat.not_even_iff_odd.mpr e8) ((hrefl_fix a).mp ⟨x,e⟩)
         rw[←Finset.sum_subset hsubA hzero]
         calc ∑p∈A,(matchS p).card≤∑_p∈A,(m.factorial*2^m):=sum_le_sum hleA
           _ = (m+1)*(m.factorial*2^m):=by rw[sum_const,smul_eq_mul,hAc]
     · let A:Finset (Bool×ZMod n):=nonId.filter (fun p=>p.1=false∧p.2≠0∧p.2+p.2≠0)
       have hzero:∀p∈nonId,p ∉ A→(matchS p).card=0:=fun p hp d9=>by
         refine card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun cyc _ hc => ?_)
         have hnsq:ah p*ah p≠1:=fun k=>hinv ((hsq cyc p hc).mpr k)
         rcases p with⟨b,a⟩
         cases b
         · have e6:a≠0:=fun e=>(mem_erase.mp hp).1 (by rw[e])
           have e7:a+a≠0:=fun e=>hnsq (by
             ext i;simp only[ah,Bool.false_eq_true,↓reduceIte,Perm.coe_mul,
               comp_apply,Equiv.coe_addLeft,←add_assoc,e,zero_add,Perm.coe_one,id_eq])
           exact d9 (mem_filter.mpr ⟨hp,rfl,e6,e7⟩)
         · exact hnsq (by ext i;simp only[ah,↓reduceIte,Perm.coe_mul,
             comp_apply,coe_fn_mk,sub_sub_cancel,Perm.coe_one,id_eq])
       have hAc:A.card≤2*m-2:=by
         let B:Finset (ZMod n):=(univ.erase 0).erase (m:ZMod n)
         have hBc:B.card=2*m-2:=by
           dsimp only[B]
           rw[card_erase_of_mem (mem_erase.mpr ⟨hm_zmod.1,mem_univ _⟩),
             card_erase_of_mem (mem_univ 0),card_univ,ZMod.card]
           dsimp only[n];omega
         rw[←hBc]
         refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun q9 q7 qa q8 e=>Prod.ext
             ((mem_filter.mp q7).2.1.trans (mem_filter.mp q8).2.1.symm) e)
         rcases(mem_filter.mp hp).2 with⟨_,e6,e7⟩
         exact mem_erase.mpr ⟨fun e=>e7 (e▸hm_zmod.2),mem_erase.mpr ⟨e6,mem_univ _⟩⟩
       have hleA:∀p∈A,(matchS p).card≤(2*m)^(2*m/3):=fun p hp=>by
         rcases p with⟨b,a⟩
         rcases(mem_filter.mp hp).2 with⟨rfl,e6,e7⟩
         exact(hcent (false,a)).trans (dx (by omega) a e6 e7)
       rw[←Finset.sum_subset (filter_subset _ nonId) hzero]
       calc ∑p∈A,(matchS p).card≤∑_p∈A,((2*m)^(2*m/3)):=sum_le_sum hleA
         _ = A.card*(2*m)^(2*m/3):=by rw[sum_const,smul_eq_mul]
         _ ≤ (2*m-2)*(2*m)^(2*m/3):=Nat.mul_le_mul_right _ hAc
         _ ≤ (m+1)*(m.factorial*2^m):=dy m hm
private theorem cG {m : ℕ} (hm : 6 ≤ m) [NeZero (2 * m)]
  (e : Perm (Fin (2 * m))) (forb : Finset (Perm (Fin (2 * m))))
  (o : forb.card * ((m + 1) * (m.factorial * 2 ^ m)) < (2 * m).factorial) :
  ∃ C : Finset (Perm (Fin (2 * m))),
   e ∈ C ∧ C.card = 2 * (2 * m) ∧ IsSetURS C ∧ Disjoint (C.erase e) forb := by
 classical
 let n:=2*m;let shifted:Finset (Perm (Fin n)):=(forb.erase e).image (fun f=>e⁻¹ * f)
 have h1not:(1:Perm (Fin n)) ∉ shifted:=by
  intro h1
  rcases mem_image.mp h1 with⟨f,hf,heq⟩
  have : f=e:=by
   calc f=e*(e⁻¹ * f):=(mul_inv_cancel_left e f).symm
     _ = e:=by rw[heq,mul_one]
  exact(mem_erase.mp hf).1 this
 have hsc:shifted.card≤forb.card:=(Finset.card_image_le).trans (Finset.card_erase_le)
 let bad:Finset (ZMod n≃Fin n):=shifted.biUnion (fun h=>univ.filter (fun cyc=>h∈al cyc))
 have hbad:bad.card<(univ:Finset (ZMod n≃Fin n)).card:=by
  have huniv:(univ:Finset (ZMod n≃Fin n)).card=n.factorial:=by
   have hc:Fintype.card (ZMod n≃Fin n)=Fintype.card (Perm (Fin n)) :=
    Fintype.card_congr (Equiv.equivCongr (bZ n) (Equiv.refl (Fin n)))
   rw[card_univ,hc,Fintype.card_perm,Fintype.card_fin]
  rw[huniv]
  calc bad.card
      ≤ ∑h∈shifted,(univ.filter (fun cyc:ZMod n≃Fin n=>h∈al cyc)).card:=Finset.card_biUnion_le
    _ ≤ ∑_h∈shifted,((m+1)*(m.factorial*2^m)) :=
        sum_le_sum fun h hh=>dE hm h (fun e1=>h1not (e1▸hh))
    _ = shifted.card*((m+1)*(m.factorial*2^m)):=by rw[sum_const,smul_eq_mul]
    _ ≤ forb.card*((m+1)*(m.factorial*2^m)):=Nat.mul_le_mul_right _ hsc
    _ < n.factorial:=o
 obtain⟨cyc,_,l⟩:=Finset.exists_mem_notMem_of_card_lt_card hbad
 rcases am (by omega:3≤n) cyc with⟨e7,e6⟩
 let HS:Finset (Perm (Fin n)):=univ.filter (fun h=>h∈al cyc)
 let C:Finset (Perm (Fin n)):=HS.map ⟨fun h=>e*h,mul_right_injective e⟩
 refine⟨C,Finset.mem_map.mpr ⟨1,mem_filter.mpr ⟨mem_univ 1,(al cyc).one_mem⟩,mul_one e⟩,
  by rw[card_map,←Fintype.card_subtype,←Nat.card_eq_fintype_card,e7],
  bG e (al cyc) e6,
  disjoint_left.mpr fun x hx Z => ?_⟩
 rcases mem_erase.mp hx with⟨Y,d9⟩
 rcases Finset.mem_map.mp d9 with⟨h,hh,rfl⟩
 have hsh:e⁻¹ * (e*h)∈shifted:=Finset.mem_image_of_mem _ (mem_erase.mpr ⟨Y,Z⟩)
 rw[inv_mul_cancel_left]at hsh
 exact l (mem_biUnion.mpr ⟨h,hsh,mem_filter.mpr ⟨mem_univ cyc,(mem_filter.mp hh).2⟩⟩)
private theorem dp {m r : ℕ} (hm : 6 ≤ m) (hr : 1 ≤ r)
    {M : Fin (r * (2 * m - 1)) → Perm (Fin (2 * m))} (hM : IsQBF (2 * m) r M)
    (e6 : r * (2 * m) * (2 * (2 * m)) * ((m + 1) * (m.factorial * 2 ^ m)) < (2 * m).factorial) :
    ∃ V : Finset (Perm (Fin (2 * m))),V.card = ((2 * (2 * m) - 1) * r) * (2 * m) ∧ IsSetURS V := by
  classical
  let n:=2*m;let _ : NeZero n:=⟨by omega⟩;let N:ℕ:=r+r*(n-1)
  have hN:N=r*n:=by
    dsimp only[N]
    obtain⟨t,ht⟩:=Nat.exists_eq_add_of_le (show 1≤n from by omega)
    rw[ht,add_tsub_cancel_left];ring
  let anchor:Fin N→Perm (Fin n):=fun i =>
    if hi:i.1<r then 1 else M ⟨i.1-r,Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
  let base:Finset (Perm (Fin n)):=insert 1 (univ.image M)
  have hbase_c:base.card≤1+r*(n-1):=by
    calc base.card≤(univ.image M).card+1:=Finset.card_insert_le _ _
      _ ≤ (univ:Finset (Fin (r*(n-1)))).card+1:=Nat.add_le_add_right Finset.card_image_le 1
      _ = 1+r*(n-1):=by rw[card_fin,add_comm]
  have _ : ∀i:Fin N,anchor i∈base:=fun i=>by
    dsimp only[anchor];split_ifs
    · exact mem_insert_self 1 _
    · exact mem_insert_of_mem (Finset.mem_image_of_mem M (mem_univ _))
  have hbuild:∀s:ℕ,(hs:s≤N)→∃C : Fin s→Finset (Perm (Fin n)),
        (∀i:Fin s,anchor ⟨i.1,by omega⟩∈C i∧(C i).card=2*n∧IsSetURS (C i) ∧
          Disjoint ((C i).erase (anchor ⟨i.1,by omega⟩)) base) ∧
        (∀i j:Fin s,i≠j→Disjoint ((C i).erase (anchor ⟨i.1,by omega⟩))
          ((C j).erase (anchor ⟨j.1,by omega⟩))):=by
    intro s
    induction s with
    | zero=>exact fun _ => ⟨fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega)with⟨C,hC,e7⟩
      let forb:Finset (Perm (Fin n)) :=
        base∪univ.biUnion (fun i:Fin s=>(C i).erase (anchor ⟨i.1,by omega⟩))
      have hfc:forb.card≤r*n*(2*n):=by
        have hbi:(univ.biUnion (fun i:Fin s =>
            (C i).erase (anchor ⟨i.1,by omega⟩))).card=s*(2*n-1):=by
          rw[card_biUnion (fun i _ j _ h=>e7 i j h),sum_congr rfl (fun i _=>by
              rw[card_erase_of_mem (hC i).1,(hC i).2.1]),sum_const,smul_eq_mul,card_fin]
        have hs1:s*(2*n-1)≤r*n*(2*n-1):=Nat.mul_le_mul_right _ (by omega)
        have hbase_le:1+r*(n-1)≤r*n:=by
          have : r*(n-1)+r=r*n:=by rw[←Nat.mul_succ];exact congrArg (r * ·) (by omega)
          omega
        calc forb.card≤base.card+s*(2*n-1):=by
              rw[←hbi];exact Finset.card_union_le _ _
          _ ≤ r*n+r*n*(2*n-1):=Nat.add_le_add (hbase_c.trans hbase_le) hs1
          _ = r*n*(2*n):=by
              conv_rhs=>rw[show 2*n=1+(2*n-1)from by omega]
              rw[mul_add,mul_one]
      obtain⟨Cs,ee,e8,eg,d9⟩:=cG hm
        (anchor ⟨s,hs⟩) forb (lt_of_le_of_lt (Nat.mul_le_mul_right _ hfc) e6)
      let C':Fin (s+1)→Finset (Perm (Fin n)):=fun i =>
        if hi:i.1<s then C ⟨i.1,hi⟩ else Cs
      refine⟨C',fun i => ?_,fun i j ef => ?_⟩
      · dsimp only[C']
        by_cases hi:i.1<s
        · simp only[hi,↓reduceDIte];exact hC ⟨i.1,hi⟩
        · have his:(⟨i.1,by omega⟩:Fin N)=⟨s,hs⟩:=Fin.ext (by dsimp only;omega)
          simp only[hi,↓reduceDIte,his]
          exact⟨ee,e8,eg,disjoint_of_subset_right subset_union_left d9⟩
      · have hsub:∀a:Fin s,Disjoint (Cs.erase (anchor ⟨s,hs⟩))
            ((C a).erase (anchor ⟨a.1,by omega⟩)):=fun a =>
          disjoint_of_subset_right
            ((Finset.subset_biUnion_of_mem (fun b:Fin s=>(C b).erase (anchor ⟨b.1,by omega⟩))
              (mem_univ a)).trans subset_union_right) d9
        dsimp only[C']
        by_cases hi:i.1<s<;>by_cases hj:j.1<s
        · simp only[hi,hj,↓reduceDIte]
          exact e7 ⟨i.1,hi⟩ ⟨j.1,hj⟩ fun e=>ef (Fin.ext (by simpa only using congrArg Fin.val e))
        · have hjs:(⟨j.1,by omega⟩:Fin N)=⟨s,hs⟩:=Fin.ext (by dsimp only;omega)
          simp only[hi,hj,↓reduceDIte,hjs];exact(hsub ⟨i.1,hi⟩).symm
        · have his:(⟨i.1,by omega⟩:Fin N)=⟨s,hs⟩:=Fin.ext (by dsimp only;omega)
          simp only[hi,hj,↓reduceDIte,his];exact hsub ⟨j.1,hj⟩
        · exact absurd (Fin.ext (by omega:i.1=j.1)) ef
  rcases hbuild N le_rfl with⟨C,hC,e7⟩
  let piece:Fin N→Finset (Perm (Fin n)):=fun i=>(C i).erase (anchor i)
  let V:Finset (Perm (Fin n)):=univ.biUnion piece
  have hVc:V.card=((2*n-1)*r)*n:=by
    rw[card_biUnion (fun i _ j _ h=>e7 i j h),
      sum_congr rfl (fun i _=>by rw[card_erase_of_mem (hC i).1,(hC i).2.1]),
      sum_const,smul_eq_mul,card_fin,hN]
    ring
  refine⟨V,hVc,fun j1 j2 e9 p q => ?_⟩
  have hsum:∀u v:Fin n,∑i:Fin N,((C i).filter (fun g=>g j1=u∧g j2=v)).card =
        (V.filter (fun g=>g j1=u∧g j2=v)).card +
        ((if j1=u∧j2=v then r else 0)+(univ.filter (fun t=>M t j1=u∧M t j2=v)).card):=by
    intro u v
    have hsplit:∀i:Fin N,((C i).filter (fun g=>g j1=u∧g j2=v)).card =
          ((piece i).filter (fun g=>g j1=u∧g j2=v)).card +
            (if anchor i j1=u∧anchor i j2=v then 1 else 0):=fun i=>by
      have hins:C i=insert (anchor i) (piece i):=(insert_erase (hC i).1).symm
      conv_lhs=>rw[hins]
      rw[Finset.filter_insert]
      split_ifs
      · rw[card_insert_of_notMem (fun h=>(notMem_erase _ _) (mem_filter.mp h).1)]
      · rw[add_zero]
    rw[sum_congr rfl (fun i _ => hsplit i),sum_add_distrib]
    have hVpart:(V.filter (fun g=>g j1=u∧g j2=v)).card =
        ∑i:Fin N,((piece i).filter (fun g=>g j1=u∧g j2=v)).card:=by
      simp only[V,Finset.filter_biUnion]
      exact card_biUnion fun i _ j _ h=>disjoint_filter_filter (e7 i j h)
    have hApart:(∑i:Fin N,if anchor i j1=u∧anchor i j2=v then 1 else 0) =
        (if j1=u∧j2=v then r else 0)+(univ.filter (fun t=>M t j1=u∧M t j2=v)).card:=by
      let l:Finset (Fin N):=univ.filter (fun i:Fin N=>i.1<r)
      let o:Finset (Fin N):=univ.filter (fun i:Fin N=>¬i.1<r)
      have hun:(univ:Finset (Fin N))=l∪o:=by
        ext i;simp only[l,o,mem_union,mem_filter,mem_univ,true_and]
        exact(iff_true_intro (em (i.1<r))).symm
      have hds:Disjoint l o:=disjoint_left.mpr fun i Y Z=>(mem_filter.mp Z).2 (mem_filter.mp Y).2
      rw[hun,sum_union hds]
      have h7:l.card=r:=by
        rw[←card_fin r]
        exact card_bij (fun i hi=>(⟨i.1,(mem_filter.mp hi).2⟩:Fin r)) (fun _ _ => mem_univ _)
          (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
          (fun a _ => ⟨⟨a.1,by omega⟩,mem_filter.mpr ⟨mem_univ _,a.2⟩,rfl⟩)
      have h1:(∑i∈l,if anchor i j1=u∧anchor i j2=v then 1 else 0) =
          if j1=u∧j2=v then r else 0:=by
        have hcon:∀i∈l,(if anchor i j1=u∧anchor i j2=v then 1 else 0) =
            if j1=u∧j2=v then 1 else 0:=fun i hi=>by
          have ha:anchor i=1:=dif_pos (mem_filter.mp hi).2;rw[ha];rfl
        rw[sum_congr rfl hcon,sum_const,smul_eq_mul,h7]
        split_ifs<;>simp only[mul_one,mul_zero]
      have h2:(∑i∈o,if anchor i j1=u∧anchor i j2=v then 1 else 0) =
          (univ.filter (fun t=>M t j1=u∧M t j2=v)).card:=by
        rw[card_filter]
        refine sum_bij (fun i hi=>(⟨i.1-r,by
            have:=(mem_filter.mp hi).2
            have hlt:i.1<r+r*(n-1):=i.2;omega⟩:Fin (r*(n-1))))
          (fun _ _ => mem_univ _)
          (fun q0 Y q4 Z e=>by
            have a:=(mem_filter.mp Y).2;have b:=(mem_filter.mp Z).2
            have:=congrArg Fin.val e;dsimp only at this;exact Fin.ext (by omega))
          (fun t _ => ⟨⟨r+t.1,Nat.add_lt_add_left t.2 r⟩,
            mem_filter.mpr ⟨mem_univ _,show ¬r+t.1<r from by omega⟩,
            Fin.ext (by dsimp only;omega)⟩)
          (fun i hi=>by
            have hge:=(mem_filter.mp hi).2
            simp only[anchor,hge,↓reduceDIte])
      rw[h1,h2]
    rw[hVpart,hApart]
  have hCsum:∑i:Fin N,((C i).filter (fun g=>g j1=p∧g j2=q)).card =
      ∑i:Fin N,((C i).filter (fun g=>g j1=q∧g j2=p)).card :=
    sum_congr rfl fun i _ => (hC i).2.2.1 j1 j2 e9 p q
  exact Nat.add_right_cancel ((hsum p q).symm.trans (hCsum.trans
    ((hsum q p).trans (congrArg _ (cw hM e9 q p)))))
private theorem c5 (m : ℕ) (hm : 6 ≤ m) : qbfMulBound (2 * m) * (2 * m) * (2 * (2 * m)) *
   ((m + 1) * (m.factorial * 2 ^ m)) < (2 * m).factorial := by
 have hle_bin:qbfMulBound (2*m)≤qbfBinBound (2*m):=(ag (2*m) (by omega) ⟨m,by omega⟩).2.1
 refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
  (Nat.mul_le_mul_right _ hle_bin))) ?_
 by_cases hm6:m=6
 · subst hm6
   have hb:qbfBinBound 12=3:=by
    rw[show(12:ℕ)=4*3 from rfl,ad (by omega),
      show 2*3=4*1+2 from rfl,aa (by omega),
      af le_rfl]
   rw[hb];norm_num[Nat.factorial]
 · by_cases hm7:m=7
   · subst hm7
     have hb:qbfBinBound 14=33:=by
      rw[show(14:ℕ)=4*3+2 from rfl,aa (by omega),
        show 2*3=4*1+2 from rfl,aa (by omega),
        af le_rfl]
     rw[hb];norm_num[Nat.factorial]
   · have hlt:qbfBinBound (2*m)<2^m:=by
       simpa only[show 2*m/2=m from by omega] using
        aD (2*m) (by omega) ⟨m,by omega⟩
     refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (le_of_lt hlt)))) ?_
     have hind:∀t:ℕ,
       let u:=8+t
       2^u*(2*u)*(2*(2*u))*((u+1)*(u.factorial*2^u))<(2*u).factorial:=by
      intro t
      induction t with
      | zero=>norm_num[Nat.factorial]
      | succ t ih =>
       dsimp only at ih ⊢;set u:=8+t
       have hfac:(2*(u+1)).factorial=(2*u+1)*(2*(u+1))*(2*u).factorial:=by
        rw[show 2*(u+1)=(2*u+1)+1 from by omega,Nat.factorial_succ,Nat.factorial_succ];ring
       have h4u:2^u*2^u=4^u:=by rw[←mul_pow];norm_num
       have hlhs:2^(u+1)*(2*(u+1))*(2*(2*(u+1)))*((u+1+1)*((u+1).factorial*2^(u+1))) =
         32*(u+1)^3*(u+2)*(4^u*u.factorial):=by
        rw[Nat.factorial_succ,pow_succ,pow_succ,←h4u];ring
       have hih':8*u^2*(u+1)*(4^u*u.factorial)<(2*u).factorial:=by
        have heq:8*u^2*(u+1)*(4^u*u.factorial) = 2^u*(2*u)*(2*(2*u))*((u+1)*(u.factorial*2^u)):=by
         rw[←h4u];ring
        exact heq.symm▸ih
       have hpoly:32*(u+1)^3*(u+2)≤(2*u+1)*(2*(u+1))*(8*u^2*(u+1)):=by
        have : 0≤t:=Nat.zero_le t;dsimp only[u];nlinarith only[this,sq_nonneg t,sq_nonneg (t^2)]
       rw[show 8+(t+1)=u+1 from by omega,hlhs,hfac]
       calc 32*(u+1)^3*(u+2)*(4^u*u.factorial)
           ≤ (2*u+1)*(2*(u+1))*(8*u^2*(u+1))*(4^u*u.factorial):=Nat.mul_le_mul_right _ hpoly
         _ = (2*u+1)*(2*(u+1))*(8*u^2*(u+1)*(4^u*u.factorial)):=by ring
         _ < (2*u+1)*(2*(u+1))*(2*u).factorial :=
             Nat.mul_lt_mul_of_pos_left hih' (Nat.mul_pos (by omega) (by omega))
     obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 8≤m from by omega)
     exact hind t
private def cB (pos : Fin 6 → ℕ) (p : Fin 6 → Fin 6) : Bool :=
 let s : Fin 6 → ℕ := fun i => (6 + pos (p ⟨(i.1 + 1) % 6, by omega⟩) - pos (p i)) % 6
 (s 0 == 1 || s 0 == 5) && (s 1 == s 0) && (s 2 == s 0) && (s 3 == s 0) && (s 4 == s 0)
private def dP : Fin 6 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
private def dQ : Fin 6 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 3 | 5 => 4
private def dH : Fin 6 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 3
private def dI : ZMod 6 ≃ Fin 6 where
 toFun i := match i.val % 6 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | _ => 3
 invFun x := (dQ x : ZMod 6)
 left_inv i := by
  have hlt:i.val<6:=i.val_lt
  rcases(by omega:i.val=0∨i.val=1∨i.val=2∨i.val=3∨i.val=4∨i.val=5) with
   h|h|h|h|h|h<;>apply val_injective 6 <;>
   simp only[h,dQ]<;>rfl
 right_inv x:=by fin_cases x<;>rfl
private def dJ : ZMod 6 ≃ Fin 6 where
 toFun i := match i.val % 6 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 3 | _ => 4
 invFun x := (dH x : ZMod 6)
 left_inv i := by
  have hlt:i.val<6:=i.val_lt
  rcases(by omega:i.val=0∨i.val=1∨i.val=2∨i.val=3∨i.val=4∨i.val=5) with
   h|h|h|h|h|h<;>apply val_injective 6 <;>
   simp only[h,dH]<;>rfl
 right_inv x:=by fin_cases x<;>rfl
private def dq : Fin 3 → Fin 6 → Fin 6
 | 0 => fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4
 | 1 => fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
 | 2 => fun | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | 5 => 1
private def b0 (i : Fin 3) : Perm (Fin 6) where
 toFun := dq i
 invFun := dq i
 left_inv x := by fin_cases i <;> fin_cases x <;> rfl
 right_inv x:=by fin_cases i<;>fin_cases x<;>rfl
private theorem dK {cyc : ZMod 6 ≃ Fin 6} {pos : Fin 6 → ℕ}
  (l : ∀ x : Fin 6, pos x = (cyc.symm x).val)
  {g : Perm (Fin 6)} (hg : g ∈ al cyc) :
  cB pos (fun k => g (cyc (k.1 : ZMod 6))) = true := by
 rcases hg with⟨⟨b,a⟩,rfl⟩
 have ha:a.val<6:=a.val_lt
 have hval:∀k:Fin 6,pos (ak cyc (b,a) (cyc (k.1:ZMod 6))) =
   (if b then(6+a.val-k.1) % 6 else(a.val+k.1) % 6):=fun k=>by
  rw[l];simp only[ak,trans_apply,symm_apply_apply]
  have hk:k.1<6:=k.2;have hkv:((k.1:ZMod 6)).val=k.1:=ZMod.val_natCast_of_lt hk
  cases b
  · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,val_add,hkv]
  · simp only[ah,↓reduceIte,coe_fn_mk]
    have hsub:(a-(k.1:ZMod 6)).val=(6+a.val-k.1) % 6:=by
     have h1:a-(k.1:ZMod 6)=(((6+a.val-k.1:ℕ):ZMod 6)):=by
      rw[Nat.cast_sub (by omega),Nat.cast_add,natCast_self,zero_add,natCast_zmod_val]
     rw[h1,val_natCast]
    exact hsub
 have heq:∀i:Fin 6,(6+pos (ak cyc (b,a) (cyc ((((i.1+1) % 6:ℕ):ZMod 6)))) -
   pos (ak cyc (b,a) (cyc (i.1:ZMod 6)))) % 6=(if b then 5 else 1):=fun i=>by
  have hi:i.1<6:=i.2;rw[hval ⟨(i.1+1) % 6,by omega⟩,hval i];dsimp only
  cases b<;>simp only[Bool.false_eq_true,↓reduceIte]<;>omega
 dsimp only[cB];simp only[heq]
 cases b<;>rfl
private def d8 : Fin 3 → ℕ → Fin 6
 | 0 => fun m => match m % 6 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
 | 1 => fun m => match m % 6 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | _ => 3
 | 2 => fun m => match m % 6 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 3 | _ => 4
private def aQF : Finset (Perm (Fin 6)) :=
  univ.filter (fun g : Perm (Fin 6) => ∀ x : Fin 6, g x ≠ x ∧ g (g x) = x)
private theorem aQf : aQF.card = 15 ∧ ∀ j1 j2 : Fin 6, j1 ≠ j2 → ∀ p q : Fin 6,
    (if j1 = p ∧ j2 = q then 3 else 0) + (aQF.filter (fun g => g j1 = p ∧ g j2 = q)).card =
    (if j1 = q ∧ j2 = p then 3 else 0) + (aQF.filter (fun g => g j1 = q ∧ g j2 = p)).card := by
  let FPF : Finset (Perm (Fin 6)) := aQF;have hFPF_le:FPF.card≤15:=by
    have hfib:∀a∈(univ.erase (0:Fin 6)),(FPF.filter (fun g=>g 0=a)).card≤3:=fun a ha=>by
      have ha0:a≠0:=(mem_erase.mp ha).1;let R:Finset (Fin 6):=(univ.erase 0).erase a
      have hRc:R.card=4:=by
        rw[card_erase_of_mem (mem_erase.mpr ⟨ha0,mem_univ a⟩),
          card_erase_of_mem (mem_univ 0),card_fin]
      obtain⟨m,hm⟩:=card_pos.mp (by omega:0<R.card)
      have hma:m≠a:=(mem_erase.mp hm).1;have hm0:m≠0:=(mem_erase.mp (mem_erase.mp hm).2).1
      have hgm:∀g:Perm (Fin 6),(∀x,g x≠x∧g (g x)=x)→g 0=a →
          g m∈R.erase m:=fun g fg g0=>mem_erase.mpr ⟨(fg m).1,
        mem_erase.mpr ⟨fun e=>hm0 (by rw[←(fg m).2,e,←g0,(fg 0).2]),
          mem_erase.mpr ⟨fun e=>hma (by rw[←(fg m).2,e,g0]),mem_univ _⟩⟩⟩
      refine(card_le_card_of_injOn (fun g=>g m)
        (fun g hg=>hgm g (mem_filter.mp (mem_filter.mp hg).1).2 (mem_filter.mp hg).2)
        (fun q5 qb q6 qc he=>Equiv.ext fun x => ?_)).trans
        (by rw[card_erase_of_mem hm,hRc])
      have q0:=(mem_filter.mp (mem_filter.mp qb).1).2
      have q4:=(mem_filter.mp (mem_filter.mp qc).1).2;have Y:q5 0=a:=(mem_filter.mp qb).2
      have Z:q6 0=a:=(mem_filter.mp qc).2;let Q:Finset (Fin 6):=(R.erase m).erase (q5 m)
      rcases card_eq_two.mp (show Q.card=2 from by
        rw[card_erase_of_mem (hgm q5 q0 Y),card_erase_of_mem hm,hRc]) with
        ⟨u,v,_,ee⟩
      by_cases hx0:x=0
      · rw[hx0,Y,Z]
      · by_cases hxa:x=a
        · have c1:q5 a=0:=by rw[←Y,(q0 0).2]
          have c2:q6 a=0:=(by rw[←Z,(q4 0).2]);rw[hxa,c1,c2]
        · have he':q5 m=q6 m:=he
          by_cases hxm:x=m
          · rw[hxm,he']
          · by_cases hxb:x=q5 m
            · have c1:q5 (q5 m)=m:=(q0 m).2
              have c2:q6 (q5 m)=m:=(by rw[he'];exact(q4 m).2);rw[hxb,c1,c2]
            · have hq:∀(g:Perm (Fin 6)),(∀z,g z≠z∧g (g z)=z) →
                  g 0=a→g m=q5 m→g x=u∨g x=v:=fun g fg g0 gm=>by
                have hmem:g x∈Q:=mem_erase.mpr
                  ⟨fun e=>hxm (g.injective (e.trans gm.symm)),mem_erase.mpr
                    ⟨fun e=>hxb (by rw[←gm,←(fg x).2,e]),mem_erase.mpr
                      ⟨fun e=>hx0 (g.injective (e.trans g0.symm)),mem_erase.mpr
                        ⟨fun e=>hxa (by rw[←g0,←(fg x).2,e]),mem_univ _⟩⟩⟩⟩
                rwa[ee,mem_insert,mem_singleton]at hmem
              have hxuv:x=u∨x=v:=by
                have hmem:x∈Q:=mem_erase.mpr ⟨hxb,mem_erase.mpr
                  ⟨hxm,mem_erase.mpr ⟨hxa,mem_erase.mpr ⟨hx0,mem_univ x⟩⟩⟩⟩
                rwa[ee,mem_insert,mem_singleton]at hmem
              rcases hxuv with rfl|rfl
              · exact((hq q5 q0 Y rfl).resolve_left (q0 x).1).trans
                  ((hq q6 q4 Z he.symm).resolve_left (q4 x).1).symm
              · exact((hq q5 q0 Y rfl).resolve_right (q0 x).1).trans
                  ((hq q6 q4 Z he.symm).resolve_right (q4 x).1).symm
    have hpart:FPF=(univ.erase (0:Fin 6)).biUnion (fun a=>FPF.filter (fun g=>g 0=a)):=by
      ext g;simp only[mem_biUnion,mem_erase,mem_univ,and_true,mem_filter]
      exact⟨fun h=>⟨g 0,((mem_filter.mp h).2 0).1,h,rfl⟩,fun⟨_,_,h,_⟩=>h⟩
    rw[hpart,card_biUnion (fun a₁ _ a₂ _ h=>disjoint_left.mpr fun g qb qc =>
      h ((mem_filter.mp qb).2.symm.trans (mem_filter.mp qc).2))]
    exact(sum_le_sum hfib).trans (by
      rw[sum_const,smul_eq_mul,card_erase_of_mem (mem_univ 0),card_fin])
  rcases bA with⟨Q2,eG,_⟩;rcases bB (by omega:2≤2) (by omega:2≤2) eG eG with⟨Q4,ek⟩
  have hQ4i:Injective Q4:=fun qd qe e=>by
    rcases card_eq_one.mp (ek.2.1 0 (Q4 qd 0) (ek.1 qd 0).1.symm)with⟨w,hw⟩
    have m1:qd∈({w}:Finset _):=hw▸mem_filter.mpr ⟨mem_univ _,rfl⟩
    have m2:qe∈({w}:Finset _):=hw▸mem_filter.mpr ⟨mem_univ _,congrArg (fun g=>g 0) e.symm⟩
    exact(mem_singleton.mp m1).trans (mem_singleton.mp m2).symm
  rcases ch (by omega:2≤4) ek with⟨Q6,eF,eE⟩
  have hset:univ.map ⟨Q6,eE hQ4i⟩=FPF:=eq_of_subset_of_card_le (fun g hg=>by
      rcases Finset.mem_map.mp hg with⟨t,_,rfl⟩;exact mem_filter.mpr ⟨mem_univ _,eF.1 t⟩)
      (by simpa only[card_map,card_univ,Fintype.card_fin] using hFPF_le)
  refine⟨by change FPF.card=15;rw[←hset,card_map,card_univ,Fintype.card_fin],fun j1 j2 e8 p q=>?_⟩
  have hcnt:∀u v:Fin 6,(FPF.filter (fun g=>g j1=u∧g j2=v)).card =
      (univ.filter (fun t=>Q6 t j1=u∧Q6 t j2=v)).card:=fun u v=>by
    rw[←hset,card_filter,sum_map,card_filter];rfl
  rw[hcnt,hcnt];exact cw eF e8 p q
private theorem aQ0 : ∃ V : Finset (Perm (Fin 6)), V.card = 9 * 6 ∧ IsSetURS V ∧
    ∃ F : Finset (Finset (Perm (Fin 6))), F.card = 60 ∧ (∀ C ∈ F, C.card = 12 ∧ IsSetURS C) ∧
      (∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) ∧
      34 ≤ (F.filter (fun C => Disjoint C V)).card := by
  classical
  let ca:ZMod 6≃Fin 6:=bZ 6
  let H:Fin 3→Subgroup (Perm (Fin 6))
    | 0=>al ca|1=>al dI|2=>al dJ
  let D:Fin 3→Finset (Perm (Fin 6)):=fun i=>univ.filter (·∈H i)
  let C:Fin 3→Finset (Perm (Fin 6)):=fun i=>(D 0).map ⟨fun h=>b0 i*h,mul_right_injective (b0 i)⟩
  have hpos_a:∀x:Fin 6,dP x=(ca.symm x).val:=fun x=>by fin_cases x<;>rfl
  have hpos_b:∀x:Fin 6,dQ x=(dI.symm x).val:=fun x=>by fin_cases x<;>rfl
  have hpos_c:∀x:Fin 6,dH x=(dJ.symm x).val:=fun x=>by fin_cases x<;>rfl
  let cycOf:Fin 3→ZMod 6≃Fin 6|0=>ca|1=>dI|2=>dJ
  let posOf:Fin 3→Fin 6→ℕ|0=>dP|1=>dQ|2=>dH
  have hc6_eq:∀(i:Fin 3) (m:ℕ),cycOf i (m:ZMod 6)=d8 i m:=fun i m=>by
    fin_cases i
    · have hv:((m:ZMod 6)).val=m % 6:=val_natCast (n:=6) m
      dsimp only[cycOf,ca,bZ,d8,coe_fn_mk]
      rcases(by omega:m % 6=0∨m % 6=1∨m % 6=2∨m % 6=3∨m % 6=4∨m % 6=5)with h|h|h|h|h|h <;>
        exact Fin.ext (by simp only[hv,h];rfl)
    · dsimp only[cycOf,dI,d8,coe_fn_mk];rw[val_natCast,Nat.mod_mod]
    · dsimp only[cycOf,dJ,d8,coe_fn_mk];rw[val_natCast,Nat.mod_mod]
  have hpos_i:∀(i:Fin 3) (x:Fin 6),posOf i x=((cycOf i).symm x).val:=fun i=>by
    fin_cases i<;>[exact hpos_a;exact hpos_b;exact hpos_c]
  have hcyc_k:∀(i:Fin 3) (b:Bool) (a:Fin 6) (x:Fin 6),ak (cycOf i) (b,(a.1:ZMod 6)) x =
        d8 i (if b then 6+a.1-posOf i x else a.1+posOf i x):=fun i b a x=>by
    rw[←hc6_eq,hpos_i i x];simp only[ak,trans_apply];refine congrArg (cycOf i) ?_
    have hx:((cycOf i).symm x).val<6:=((cycOf i).symm x).val_lt
    cases b
    · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,Nat.cast_add,natCast_zmod_val]
    · have hle:((cycOf i).symm x).val≤6+a.1:=by omega
      simp only[ah,↓reduceIte,coe_fn_mk,Nat.cast_sub hle,Nat.cast_add,
        natCast_self,zero_add,natCast_zmod_val]
  have hnot_in:∀(cyc:ZMod 6≃Fin 6) (pos:Fin 6→ℕ),(∀x,pos x=(cyc.symm x).val)→∀g:Perm (Fin 6),
      cB pos (fun k=>g (cyc (k.1:ZMod 6)))=false→g ∉ al cyc :=
    fun _ _ hp g hf hg=>Bool.false_ne_true (hf.symm.trans (dK hp hg))
  have hD_inter:∀i j:Fin 3,i≠j→Disjoint ((D i).erase 1) ((D j).erase 1):=by
    have hpair:∀(l o:ZMod 6≃Fin 6) (qf:Fin 6→ℕ),(∀x,qf x=(o.symm x).val) →
        (∀b:Bool,∀a:Fin 6,(b,a)≠(false,0) →
          cB qf (fun k=>ak l (b,(a.1:ZMod 6)) (o (k.1:ZMod 6)))=false) →
        Disjoint ((univ.filter (·∈al l)).erase 1)
          ((univ.filter (·∈al o)).erase 1):=by
      intro l o qf q8 e7;refine disjoint_left.mpr fun g q7 eO => ?_
      rcases mem_erase.mp q7 with⟨ew,eD⟩
      rcases(mem_filter.mp eD).2 with⟨⟨b,a⟩,rfl⟩
      have haf:(b,(⟨a.val,a.val_lt⟩:Fin 6))≠(false,0):=fun e=>ew (by
        have hb:b=false:=(Prod.mk.inj e).1
        have ha0:a=0:=val_injective 6 (congrArg Fin.val (Prod.mk.inj e).2);subst hb ha0;ext x
        simp only[ak,ah,Bool.false_eq_true,↓reduceIte,trans_apply,
          Equiv.coe_addLeft,zero_add,apply_symm_apply,Perm.coe_one,id_eq])
      have hcast:((a.val:ℕ):ZMod 6)=a:=natCast_zmod_val a;have hf:=e7 b ⟨a.val,a.val_lt⟩ haf
      dsimp only at hf;rw[hcast]at hf
      exact hnot_in o qf q8 _ hf (mem_filter.mp (mem_erase.mp eO).2).2
    have h01:Disjoint ((D 0).erase 1) ((D 1).erase 1):=hpair (cycOf 0) (cycOf 1) dQ
      hpos_b fun b a h=>by
        simp only[hcyc_k,hc6_eq];dsimp only[posOf]
        cases b<;>fin_cases a<;>first|exact absurd rfl h|rfl
    have h02:Disjoint ((D 0).erase 1) ((D 2).erase 1):=hpair (cycOf 0) (cycOf 2) dH
      hpos_c fun b a h=>by
        simp only[hcyc_k,hc6_eq];dsimp only[posOf]
        cases b<;>fin_cases a<;>first|exact absurd rfl h|rfl
    have h12:Disjoint ((D 1).erase 1) ((D 2).erase 1):=hpair (cycOf 1) (cycOf 2) dH
      hpos_c fun b a h=>by
        simp only[hcyc_k,hc6_eq];dsimp only[posOf]
        cases b<;>fin_cases a<;>first|exact absurd rfl h|rfl
    intro i j eg
    fin_cases i<;>fin_cases j <;>
      first|exact absurd rfl eg|exact h01|exact h01.symm|exact h02|exact h02.symm |
        exact h12|exact h12.symm
  have hCD:∀i j:Fin 3,Disjoint (C i) (D j):=by
    have e7:∀(i:Fin 3) (o:ZMod 6≃Fin 6) (qf:Fin 6→ℕ),(∀x,qf x=(o.symm x).val) →
        (∀b:Bool,∀a:Fin 6,cB qf (fun k=>dq i (ak ca (b,(a.1:ZMod 6)) (o (k.1:ZMod 6))))=false) →
        Disjoint (C i) (univ.filter (·∈al o)):=by
      intro i o qf q8 hf;refine disjoint_left.mpr fun g eN eM => ?_
      rcases Finset.mem_map.mp eN with⟨h,hh,rfl⟩
      rcases(mem_filter.mp hh).2 with⟨⟨b,a⟩,rfl⟩
      have h1:=hf b ⟨a.val,a.val_lt⟩;dsimp only at h1;rw[natCast_zmod_val a]at h1
      have h1':cB qf (fun k=>(b0 i*ak ca (b,a)) (o (k.1:ZMod 6)))=false:=h1
      exact hnot_in o qf q8 _ h1' (mem_filter.mp eM).2
    intro i j
    fin_cases j
    · exact e7 i (cycOf 0) dP hpos_a fun b a=>by
        simp only[show ca=cycOf 0 from rfl,hcyc_k,hc6_eq];dsimp only[posOf]
        fin_cases i<;>cases b<;>fin_cases a<;>rfl
    · exact e7 i (cycOf 1) dQ hpos_b fun b a=>by
        simp only[show ca=cycOf 0 from rfl,hcyc_k,hc6_eq];dsimp only[posOf]
        fin_cases i<;>cases b<;>fin_cases a<;>rfl
    · exact e7 i (cycOf 2) dH hpos_c fun b a=>by
        simp only[show ca=cycOf 0 from rfl,hcyc_k,hc6_eq];dsimp only[posOf]
        fin_cases i<;>cases b<;>fin_cases a<;>rfl
  have hCC:∀i j:Fin 3,i≠j→Disjoint (C i) (C j):=by
    intro i j eg;refine disjoint_left.mpr fun g qb qc => ?_
    rcases Finset.mem_map.mp qb with⟨qg,q9,rfl⟩;rcases Finset.mem_map.mp qc with⟨qh,qa,heq⟩
    have hmem:(b0 j)⁻¹ * b0 i∈H 0:=by
      have h12:(b0 j)⁻¹ * b0 i=qh*qg⁻¹:=by
        calc (b0 j)⁻¹ * b0 i=(b0 j)⁻¹ * (b0 i*qg)*qg⁻¹:=by group
          _ = (b0 j)⁻¹ * (b0 j*qh)*qg⁻¹:=by rw[show b0 i*qg=b0 j*qh from heq.symm]
          _ = qh*qg⁻¹:=by group
      rw[h12]
      exact(H 0).mul_mem (mem_filter.mp qa).2
        ((H 0).inv_mem (mem_filter.mp q9).2)
    have hinv_j:(b0 j)⁻¹ = b0 j:=by
      apply mul_left_cancel (a:=b0 j);rw[mul_inv_cancel]
      ext x;fin_cases j<;>fin_cases x<;>rfl
    rw[hinv_j]at hmem
    have hf:cB dP (fun k=>(b0 j*b0 i) (ca (k.1:ZMod 6)))=false:=by
      change cB dP (fun k=>dq j (dq i (ca (k.1:ZMod 6))))=false
      simp only[show ca=cycOf 0 from rfl,hc6_eq]
      fin_cases i<;>fin_cases j<;>first|exact absurd rfl eg|rfl
    exact hnot_in ca dP hpos_a _ hf hmem
  let FPF:Finset (Perm (Fin 6)):=aQF;have hFPF_c:FPF.card=15:=aQf.1;have hFPF_sym:=aQf.2
  let U:Finset (Perm (Fin 6)):=(univ.biUnion (fun i:Fin 3=>(D i).erase 1))∪univ.biUnion C
  have h1notU:(1:Perm (Fin 6)) ∉ U:=by
    intro h1;rcases mem_union.mp h1 with hL|hR
    · rcases mem_biUnion.mp hL with⟨i,_,hi⟩;exact(mem_erase.mp hi).1 rfl
    · rcases mem_biUnion.mp hR with⟨i,_,hi⟩
      exact disjoint_left.mp (hCD i 0) hi (mem_filter.mpr ⟨mem_univ 1,(H 0).one_mem⟩)
  have hFPF_sub:FPF⊆U:=by
    have h4:∀(c:ZMod 6≃Fin 6),∀p∈({(false,(3:ZMod 6)),(true,1),(true,3),(true,5)} :
          Finset (Bool×ZMod 6)),
        ak c p∈FPF∧ak c p∈(univ.filter (·∈al c)).erase 1:=by
      intro c p hp;have hfpf:∀x:Fin 6,ak c p x≠x∧ak c p (ak c p x)=x:=fun x=>by
        simp only[ak,trans_apply,symm_apply_apply]
        set y:ZMod 6:=c.symm x
        have hy:y.val<6:=y.val_lt
        refine⟨fun e => ?_,(congrArg c ?_).trans (c.apply_symm_apply x)⟩
        · have ey:ah p y=y:=c.injective (e.trans (c.apply_symm_apply x).symm)
          simp only[mem_insert,mem_singleton]at hp
          rcases hp with rfl|rfl|rfl|rfl <;>
            (have hv:=congrArg ZMod.val ey
             simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,coe_fn_mk]at hv
             rcases(by omega:y.val=0∨y.val=1∨y.val=2∨y.val=3∨y.val=4∨y.val=5)with h|h|h|h|h|h <;>
               (have hy':y=(y.val:ZMod 6):=(natCast_zmod_val y).symm
                rw[hy',h]at hv;cases hv))
        · simp only[mem_insert,mem_singleton]at hp
          rcases hp with rfl|rfl|rfl|rfl
          · simp only[ah,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,←add_assoc]
            change(0:ZMod 6)+y=y;exact zero_add y
          · exact sub_sub_cancel 1 y
          · exact sub_sub_cancel 3 y
          · exact sub_sub_cancel 5 y
      exact⟨mem_filter.mpr ⟨mem_univ _,hfpf⟩,
        mem_erase.mpr ⟨fun e=>(hfpf 0).1 (congrArg (fun g:Perm (Fin 6)=>g 0) e),
          mem_filter.mpr ⟨mem_univ _,p,rfl⟩⟩⟩
    let Q4:Finset (Bool×ZMod 6):={(false,3),(true,1),(true,3),(true,5)}
    have hQ4c:Q4.card=4:=by
      have h13:(1:ZMod 6)≠3:=fun e=>by cases congrArg ZMod.val e
      have h15:(1:ZMod 6)≠5:=fun e=>by cases congrArg ZMod.val e
      have h35:(3:ZMod 6)≠5:=fun e=>by cases congrArg ZMod.val e
      simp only[Q4,card_insert_of_notMem,mem_insert,mem_singleton,
        Prod.mk.injEq,Bool.false_eq_true,false_and,h13,h15,h35,and_false,or_self,
        not_false_eq_true,card_singleton]
    let fpfD:Fin 3→Finset (Perm (Fin 6))
      | 0=>Q4.map ⟨ak ca,a6 (by omega) ca⟩
      | 1=>Q4.map ⟨ak dI,a6 (by omega) dI⟩
      | 2=>Q4.map ⟨ak dJ,a6 (by omega) dJ⟩
    have hfpfD_sub:∀i:Fin 3,fpfD i⊆(D i).erase 1∧fpfD i⊆FPF:=fun i=>by
      fin_cases i<;>refine⟨fun g hg => ?_,fun g hg => ?_⟩ <;>
        (rcases Finset.mem_map.mp hg with⟨p,hp,rfl⟩
         first|exact(h4 _ p hp).2|exact(h4 _ p hp).1)
    let remS:Finset (Perm (Fin 6)):=univ.image b0
    have hrem_in:remS⊆univ.biUnion C∧remS⊆FPF∧remS.card=3:=by
      refine⟨fun g hg => ?_,fun g hg => ?_,?_⟩
      · rcases mem_image.mp hg with⟨i,_,rfl⟩
        exact mem_biUnion.mpr ⟨i,mem_univ i,Finset.mem_map.mpr
          ⟨1,mem_filter.mpr ⟨mem_univ 1,(H 0).one_mem⟩,mul_one _⟩⟩
      · rcases mem_image.mp hg with⟨i,_,rfl⟩
        refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
        refine⟨?_,?_⟩
        · intro e;fin_cases i<;>fin_cases x<;>cases e
        · fin_cases i<;>fin_cases x<;>rfl
      · rw[card_image_of_injective _ (fun i j e=>by
          have h1:=congrArg (fun g:Perm (Fin 6)=>(g 1).1) e
          fin_cases i<;>fin_cases j<;>first|rfl|cases h1),card_fin]
    let K:Finset (Perm (Fin 6)):=univ.biUnion fpfD∪remS
    have hKsub:K⊆FPF∧K⊆U :=
      ⟨Finset.union_subset (Finset.biUnion_subset.mpr fun i _ => (hfpfD_sub i).2) hrem_in.2.1,
       Finset.union_subset_union
         (Finset.biUnion_mono fun i _ => (hfpfD_sub i).1) hrem_in.1⟩
    have hdU:Disjoint (univ.biUnion (fun i:Fin 3=>(D i).erase 1))
        (univ.biUnion C):=disjoint_left.mpr fun g h1 h2=>by
      rcases mem_biUnion.mp h1 with⟨i,_,hi⟩
      rcases mem_biUnion.mp h2 with⟨j,_,hj⟩
      exact disjoint_left.mp (hCD j i) hj (erase_subset 1 (D i) hi)
    have hKc:K.card=15:=by
      rw[card_union_of_disjoint (disjoint_of_subset_left
          (Finset.biUnion_mono fun i _ => (hfpfD_sub i).1)
          (disjoint_of_subset_right hrem_in.1 hdU)),
        card_biUnion (fun i _ j _ h=>disjoint_of_subset_left (hfpfD_sub i).1
          (disjoint_of_subset_right (hfpfD_sub j).1 (hD_inter i j h))),
        sum_congr rfl (fun i _=>show(fpfD i).card=4 from by
          fin_cases i
          · exact(card_map _).trans hQ4c
          · exact(card_map _).trans hQ4c
          · exact(card_map _).trans hQ4c),sum_const,smul_eq_mul,card_fin,hrem_in.2.2]
    have hKeq:K=FPF:=eq_of_subset_of_card_le hKsub.1 (by omega);exact hKeq▸hKsub.2
  have hDc:∀i:Fin 3,(D i).card=12∧IsSetURS (D i)∧(1:Perm (Fin 6))∈D i:=by
    intro i
    have hgt:Nat.card (H i)=12∧IsGenerouslyTransitive (H i):=by
      fin_cases i
      · exact am (by omega) ca
      · exact am (by omega) dI
      · exact am (by omega) dJ
    exact⟨by rw[←Fintype.card_subtype,←Nat.card_eq_fintype_card,hgt.1],aH (H i) hgt.2,
      mem_filter.mpr ⟨mem_univ 1,(H i).one_mem⟩⟩
  have hCc:∀i:Fin 3,(C i).card=12∧IsSetURS (C i):=fun i=>⟨by rw[card_map,(hDc 0).1],
     bG (b0 i) (H 0) (am (by omega) ca).2⟩
  have hdDC:Disjoint (univ.biUnion (fun i:Fin 3=>(D i).erase 1))
      (univ.biUnion C):=disjoint_left.mpr fun g h1 h2=>by
    rcases mem_biUnion.mp h1 with⟨i,_,hi⟩
    rcases mem_biUnion.mp h2 with⟨j,_,hj⟩
    exact disjoint_left.mp (hCD j i) hj (erase_subset 1 (D i) hi)
  have hUc:U.card=69:=by
    rw[card_union_of_disjoint hdDC,card_biUnion (fun i _ j _ h=>hD_inter i j h),
      sum_congr rfl (fun i _=>by
        rw[card_erase_of_mem (hDc i).2.2,(hDc i).1]),card_biUnion (fun i _ j _ h=>hCC i j h),
      sum_congr rfl (fun i _ => (hCc i).1),sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_fin]
  let V:Finset (Perm (Fin 6)):=U\FPF
  have hVc:V.card=9*6:=by rw[card_sdiff_of_subset hFPF_sub,hUc,hFPF_c]
  have hVS:IsSetURS V:=by
    intro j1 j2 e8 p q
    have hrel:∀u v:Fin 6,(∑i:Fin 3,((D i).filter (fun g=>g j1=u∧g j2=v)).card) +
          (∑i:Fin 3,((C i).filter (fun g=>g j1=u∧g j2=v)).card) =
        (V.filter (fun g=>g j1=u∧g j2=v)).card+((if j1=u∧j2=v then 3 else 0) +
            (FPF.filter (fun g=>g j1=u∧g j2=v)).card):=by
      intro u v;let P:Perm (Fin 6)→Prop:=fun g=>g j1=u∧g j2=v
      have hDs:∀i:Fin 3,((D i).filter P).card =
          (((D i).erase 1).filter P).card+(if j1=u∧j2=v then 1 else 0):=fun i=>by
        conv_lhs=>rw[←insert_erase (hDc i).2.2]
        rw[Finset.filter_insert]
        by_cases h1:j1=u∧j2=v
        · rw[if_pos (show P 1 from h1),if_pos h1,card_insert_of_notMem
            (fun h=>(notMem_erase _ _) (mem_filter.mp h).1)]
        · rw[if_neg (show ¬P 1 from h1),if_neg h1,add_zero]
      have hUp:(U.filter P).card =
          (∑i:Fin 3,(((D i).erase 1).filter P).card)+∑i:Fin 3,((C i).filter P).card:=by
        dsimp only[U]
        rw[filter_union,card_union_of_disjoint (disjoint_filter_filter hdDC),
          Finset.filter_biUnion,Finset.filter_biUnion,
          card_biUnion (fun i _ j _ h=>disjoint_filter_filter (hD_inter i j h)),
          card_biUnion (fun i _ j _ h=>disjoint_filter_filter (hCC i j h))]
      have hVp:(U.filter P).card=(V.filter P).card+(FPF.filter P).card:=by
        rw[←card_union_of_disjoint
          (disjoint_filter_filter disjoint_sdiff_self_left),←filter_union,
          sdiff_union_of_subset hFPF_sub]
      rw[sum_congr rfl (fun i _ => hDs i),sum_add_distrib,sum_const,smul_eq_mul,card_fin]
      change(∑i:Fin 3,(((D i).erase 1).filter P).card) +
          3*(if j1=u∧j2=v then 1 else 0)+∑i:Fin 3,((C i).filter P).card =
        (V.filter P).card+((if j1=u∧j2=v then 3 else 0)+(FPF.filter P).card)
      split_ifs<;>omega
    have h1:=hrel p q;have h2:=hrel q p
    have h3:(∑i:Fin 3,((D i).filter (fun g=>g j1=p∧g j2=q)).card) =
        ∑i:Fin 3,((D i).filter (fun g=>g j1=q∧g j2=p)).card :=
      sum_congr rfl fun i _ => (hDc i).2.1 j1 j2 e8 p q
    have h4:(∑i:Fin 3,((C i).filter (fun g=>g j1=p∧g j2=q)).card) =
        ∑i:Fin 3,((C i).filter (fun g=>g j1=q∧g j2=p)).card :=
      sum_congr rfl fun i _ => (hCc i).2 j1 j2 e8 p q
    have h5:=hFPF_sym j1 j2 e8 p q;dsimp only[FPF]at h1 h2;omega
  rcases bK (H 0)
    (am (by omega) ca).1
    (am (by omega) ca).2 with⟨F,eo,e6,d9,et⟩
  have hFc:F.card=60:=by norm_num[Nat.factorial]at eo;omega
  have hfree:34≤(F.filter (fun C0=>Disjoint C0 V)).card:=by
    let hit:=F.filter (fun C0=>¬Disjoint C0 V)
    have hsum:(F.filter (fun C0=>Disjoint C0 V)).card+hit.card=60:=by
      rw[←hFc];exact card_filter_add_card_filter_not _
    let roots:Finset (Perm (Fin 6)):=insert 1 ((univ.image b0)∪((D 1).erase 1)∪((D 2).erase 1))
    have hrc:roots.card≤26:=by
      have c1:((D 1).erase 1).card=11:=by rw[card_erase_of_mem (hDc 1).2.2,(hDc 1).1]
      have c2:((D 2).erase 1).card=11:=by rw[card_erase_of_mem (hDc 2).2.2,(hDc 2).1]
      have c3:(univ.image b0).card≤3:=Finset.card_image_le.trans (by rw[card_fin])
      have u1:=Finset.card_insert_le (1:Perm (Fin 6)) ((univ.image b0∪(D 1).erase 1)∪(D 2).erase 1)
      have u2:=Finset.card_union_le (univ.image b0∪(D 1).erase 1) ((D 2).erase 1)
      have u3:=Finset.card_union_le (univ.image b0) ((D 1).erase 1)
      change roots.card ≤ _ at u1;omega
    let cosOf:Perm (Fin 6)→Finset (Perm (Fin 6)):=fun r =>
      (D 0).map ⟨fun u=>r*u,mul_right_injective r⟩
    have hhit_sub:hit⊆roots.image cosOf:=by
      intro C0 eP
      rcases mem_filter.mp eP with⟨eH,eJ⟩
      obtain⟨g,eC,eL⟩:=Finset.not_disjoint_iff.mp eJ
      have hgU:g∈U:=(Finset.mem_sdiff.mp eL).1
      have hpick:∃r∈roots,g∈cosOf r:=by
        rcases mem_union.mp hgU with hL|hR
        · rcases mem_biUnion.mp hL with⟨i,_,hi⟩
          fin_cases i
          · exact⟨1,mem_insert_self 1 _,Finset.mem_map.mpr ⟨g,(mem_erase.mp hi).2,one_mul g⟩⟩
          · exact⟨g,mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_right _ hi)),Finset.mem_map.mpr ⟨1,(hDc 0).2.2,mul_one g⟩⟩
          · exact⟨g,mem_insert_of_mem (Finset.mem_union_right _ hi),
              Finset.mem_map.mpr ⟨1,(hDc 0).2.2,mul_one g⟩⟩
        · rcases mem_biUnion.mp hR with⟨i,_,hi⟩
          exact⟨b0 i,mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem b0 (mem_univ i)))),hi⟩
      rcases hpick with⟨r,hr,eK⟩
      have hcos_eq:cosOf r=C0:=by
        by_contra e8
        exact disjoint_left.mp (d9 (cosOf r) (et r) C0 eH e8) eK eC
      exact mem_image.mpr ⟨r,hr,hcos_eq⟩
    have hhc:hit.card≤26:=(card_le_card hhit_sub).trans (Finset.card_image_le.trans hrc);omega
  exact⟨V,hVc,hVS,F,hFc,e6,d9,hfree⟩
private theorem aQ : (∃ V : Finset (Perm (Fin 6)), V.card = 9 * 6 ∧ IsSetURS V ∧
      ∃ F : Finset (Finset (Perm (Fin 6))),F.card = 60 ∧ (∀ C ∈ F, C.card = 12 ∧ IsSetURS C) ∧
        (∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) ∧
        34 ≤ (F.filter (fun C => Disjoint C V)).card) ∧
    (∀ k : ℕ, Odd k → 9 ≤ k → k ≤ 111 → ∃ A, IsSimpleURS 6 k A) := by
  refine⟨aQ0,fun k ef eQ eR => ?_⟩
  rcases aQ0 with⟨V,hVc,hVS,F,hFc,e6,d9,hfree⟩
  by_cases hle77:k≤77
  · let t:ℕ:=(k-9)/2
    have hk:k=9+2*t:=by obtain⟨u,rfl⟩:=ef;omega
    rcases aB hVc hVS e6 d9
      (show t≤(F.filter (fun C0=>Disjoint C0 V)).card from by omega)with⟨W,e9,eh⟩
    rw[←hk]at e9;exact ar (by omega) e9 eh
  · let k':ℕ:=120-k
    have ht:(k'-9)/2≤(F.filter (fun C0=>Disjoint C0 V)).card:=by obtain⟨u,rfl⟩:=ef;omega
    have hk':k'=9+2*((k'-9)/2):=by obtain⟨u,rfl⟩:=ef;omega
    rcases aB hVc hVS e6 d9 ht with⟨W,e9,eh⟩
    rw[←hk']at e9;have h120:(6-1).factorial=120:=rfl
    have hcomp:=(simpleURS_duality_even_and_pow2_iff.2.1 6 k' (by omega)
      (by rw[h120];omega)).mp (ar (by omega) e9 eh)
    rwa[h120,show 120-k'=k from by omega]at hcomp
private def bw (k : ℕ) : ℕ :=
 match k % 7 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 7 | _ => 5
private def bT : ℕ → ℕ
 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 6 | 6 => 4 | 7 => 5 | _ => 0
private def aq (a b : ℕ) : ℕ :=
 if a = 0 ∨ b = 0 then 0 else bw (bT a + bT b)
private def b3 (a : ℕ) : ℕ :=
 if a = 0 then 0 else bw (7 - bT a)
private theorem ao : (∀ a < 8, ∀ b < 8, aq a b < 8 ∧ (a ^^^ b) < 8) ∧
  (∀ a : Fin 7, ∀ b < 8, aq (b3 (a.1 + 1)) (aq (a.1 + 1) b) = b ∧
   aq (a.1 + 1) (aq (b3 (a.1 + 1)) b) = b) ∧
  (∀ a : Fin 7, ∀ b < 8, ∀ c < 8,
   aq (a.1 + 1) ((b ^^^ c)) = ((aq (a.1 + 1) b) ^^^ (aq (a.1 + 1) c))) ∧
  (∀ a : Fin 7, b3 (a.1 + 1) < 8 ∧ aq (a.1 + 1) 1 = a.1 + 1 ∧ aq (a.1 + 1) 0 = 0) := by
 have fin8:∀P:ℕ→Prop,(∀x:Fin 8,P x.1)→∀n<8,P n:=fun _ h n hn=>h ⟨n,hn⟩
 refine⟨fin8 _ fun a=>fin8 _ fun b=>⟨by fin_cases a<;>fin_cases b<;>norm_num[aq,bw,bT],
    Nat.xor_lt_two_pow (n:=3) (by exact a.2) (by exact b.2)⟩,
  fun a=>fin8 _ fun b=>by fin_cases a<;>fin_cases b<;>exact⟨rfl,rfl⟩,
  fun a=>fin8 _ fun b=>fin8 _ fun c=>by fin_cases a<;>fin_cases b<;>fin_cases c<;>rfl,
  fun a=>by
   fin_cases a<;>refine⟨?_,rfl,rfl⟩<;>norm_num[b3,bw,bT]⟩
private theorem cx : (∀ (a df : Fin 7) (zf : Fin 8),
      aq (b3 (aq (a.1 + 1) (df.1 + 1))) (aq (a.1 + 1) zf.1) = aq (b3 (df.1 + 1)) zf.1) ∧
    (∀ a wf : Fin 7, 1 ≤ aq (a.1 + 1) (wf.1 + 1) ∧ aq (a.1 + 1) (wf.1 + 1) ≤ 7) := by
  have hle0:∀k:Fin 7,bT (bw k.1)=k.1∧1≤bw k.1∧bw k.1≤7:=fun k=>by fin_cases k<;>norm_num[bw,bT]
  have hle:∀k:ℕ,bT (bw k)=k % 7∧1≤bw k∧bw k≤7:=fun k=>by
    have he:bw k=bw (k % 7):=by dsimp only[bw];rw[Nat.mod_mod]
    rw[he];exact hle0 ⟨k % 7,Nat.mod_lt k (by omega)⟩
  have hlt:∀u:Fin 7,bT (u.1+1)<7:=fun u=>by fin_cases u<;>norm_num[bT]
  refine⟨fun a df zf => ?_,fun a wf => ?_⟩
  · by_cases hz:zf.1=0
    · simp only[aq,hz,or_true,↓reduceIte]
    · set la:=bT (a.1+1);set ld:=bT (df.1+1);set lz:=bT zf.1
      have ha0:a.1+1≠0:=by omega
      have hd0:df.1+1≠0:=by omega
      have hfn:∀k,bw k≠0:=fun k=>by have:=(hle k).2.1;omega
      have hmn:∀x y,x≠0→y≠0→aq x y=bw (bT x+bT y):=fun x y hx hy=>if_neg (not_or.mpr ⟨hx,hy⟩)
      have hin:∀x,x≠0→b3 x=bw (7-bT x):=fun x hx=>if_neg hx
      change aq (b3 (aq (a.1+1) (df.1+1))) (aq (a.1+1) zf.1)=aq (b3 (df.1+1)) zf.1
      rw[hmn (a.1+1) (df.1+1) ha0 hd0,hmn (a.1+1) zf.1 ha0 hz,
        hin _ (hfn _),hin _ hd0,hmn _ _ (hfn _) (hfn _),hmn _ _ (hfn _) hz]
      change bw (bT (bw (7-bT (bw (la+ld))))+bT (bw (la+lz)))=bw (bT (bw (7-ld))+lz)
      rw[(hle (la+ld)).1,(hle (la+lz)).1,(hle (7-(la+ld) % 7)).1,(hle (7-ld)).1];dsimp only[bw]
      have c1:=hlt a;have c2:=hlt df
      have c3:lz<7:=by simpa only[lz,show zf.1-1+1=zf.1 from by omega] using hlt ⟨zf.1-1,by omega⟩
      exact congrArg (fun r:ℕ=>match r with
        | 0=>1|1=>2|2=>4|3=>3|4=>6|5=>7|_ => 5)
        (show((7-(la+ld) % 7) % 7+(la+lz) % 7) % 7=((7-ld) % 7+lz) % 7 from by omega)
  · simp only[aq,show a.1+1≠0 from by omega,show wf.1+1≠0 from by omega,or_self,↓reduceIte]
    exact(hle _).2
private def aj (a : Fin 7) (b : Fin 8) : Perm (Fin 10) where
 toFun x := if h : x.1 < 8 then
  ⟨(aq (a.1 + 1) x.1) ^^^ b.1, lt_trans
   (ao.1 _ (ao.1 (a.1 + 1) (by omega) x.1 h).1 b.1 b.2).2 (by omega)⟩ else x
 invFun y := if h : y.1 < 8 then
  ⟨aq (b3 (a.1 + 1)) (y.1 ^^^ b.1), lt_trans
   (ao.1 _ (ao.2.2.2 a).1 _ (ao.1 y.1 h b.1 b.2).2).1 (by omega)⟩ else y
 left_inv x := by
  by_cases hx:x.1<8
  · have h1:((aq (a.1+1) x.1)^^^b.1)<8:=(ao.1 _ (ao.1 (a.1+1) (by omega) x.1 hx).1 b.1 b.2).2
    simp only[hx,h1,↓reduceDIte];ext;dsimp only
    rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,(ao.2.1 a x.1 hx).1]
  · simp only[hx,↓reduceDIte]
 right_inv y:=by
  by_cases hy:y.1<8
  · have hxb:(y.1^^^b.1)<8:=(ao.1 y.1 hy b.1 b.2).2
    have h1:aq (b3 (a.1+1)) (y.1^^^b.1)<8:=(ao.1 _ (ao.2.2.2 a).1 _ hxb).1
    simp only[hy,h1,↓reduceDIte];ext;dsimp only
    rw[(ao.2.1 a _ hxb).2,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · simp only[hy,↓reduceDIte]
private def cC (p : Fin 10 → Fin 10) (y : Fin 10) : ℕ :=
 if p 0 = y then 0 else if p 1 = y then 1 else if p 2 = y then 2 else if p 3 = y then 3
 else if p 4 = y then 4 else if p 5 = y then 5 else if p 6 = y then 6 else if p 7 = y then 7
 else if p 8 = y then 8 else 9
private theorem bm (g : Perm (Fin 10)) (y : Fin 10) : cC g y = (g.symm y).1 := by
 have heq:∀k:Fin 10,g k=y↔k=g.symm y:=fun _ => (eq_symm_apply g).symm;dsimp only[cC];simp only[heq]
 generalize g.symm y=z;fin_cases z<;>rfl
private theorem b4 (a : Fin 7) : aj a 0 8 = 8 ∧ aj a 0 9 = 9 ∧ aj a 0 0 = 0 ∧
  (aj a 0).symm 8 = 8 ∧ (aj a 0).symm 9 = 9 ∧ (aj a 0).symm 0 = 0 := by
 have h0:aj a 0 0=0:=Fin.ext (by
  change(if h:(0:ℕ)<8 then _ else(0:Fin 10)).1=0
  rw[dif_pos (by omega)];change(aq (a.1+1) 0)^^^0=0
  rw[(ao.2.2.2 a).2.2];rfl)
 exact⟨rfl,rfl,h0,rfl,rfl,(aj a 0).injective (by rw[apply_symm_apply,h0])⟩
private def cD (P : ℕ → Bool) (d x0 x1 x2 x3 : ℕ) : ℕ :=
 if P x0 then x0 else if P x1 then x1 else if P x2 then x2 else if P x3 then x3 else d
private theorem dz (P Q : ℕ → Bool) (l : Fin 10 → Fin 10)
  (o : ∀ w : Fin 10, P (l w).1 = Q w.1) (d : ℕ) (w0 w1 w2 w3 : Fin 10) :
  (cD P d (l w0).1 (l w1).1 (l w2).1 (l w3).1 = d ∧ cD Q d w0.1 w1.1 w2.1 w3.1 = d) ∨
  ∃ w : Fin 10, Q w.1 = true ∧ cD P d (l w0).1 (l w1).1 (l w2).1 (l w3).1 = (l w).1 ∧
   cD Q d w0.1 w1.1 w2.1 w3.1 = w.1 := by
 dsimp only[cD];rw[o w0,o w1,o w2,o w3]
 cases c0:Q w0.1
 · cases c1:Q w1.1
   · cases c2:Q w2.1
     · cases c3:Q w3.1
       · exact Or.inl ⟨rfl,rfl⟩
       · exact Or.inr ⟨w3,c3,rfl,rfl⟩
     · exact Or.inr ⟨w2,c2,rfl,rfl⟩
   · exact Or.inr ⟨w1,c1,rfl,rfl⟩
 · exact Or.inr ⟨w0,c0,rfl,rfl⟩
private def dX (x0 x1 x2 x3 : ℕ) (f : ℕ → ℕ) : ℕ :=
 let u := cD (fun z => (1 ≤ z && z ≤ 7)) 0 x0 x1 x2 x3
 if 1 ≤ u ∧ u ≤ 7 then
  let sc : ℕ → ℕ := fun z => if 8 ≤ z then z else aq (b3 u) z
  sc x0 + 10 * (sc x1 + 10 * (sc x2 + 10 * (sc x3 + 10 * sc (f u))))
 else 999999
private def cj (p : Fin 10 → Fin 10) : ℕ := dX (p 8).1 (p 9).1 (p 0).1 (cC p 8)
 (fun z => if hz : z < 10 then (p ⟨z, hz⟩).1 else 0)
private def dY (x0 x1 x2 x3 : ℕ) (f : ℕ → ℕ) : ℕ :=
 let u := cD (fun z => Nat.blt z 8) 10 x0 x1 x2 x3
 let v := cD (fun z => (Nat.blt z 8 && !(z == u))) 10 x0 x1 x2 x3
 if u < 8 ∧ v < 8 then
  let nm : ℕ → ℕ := fun z => if 8 ≤ z then z else aq (b3 (u ^^^ v)) (z ^^^ u)
  nm x0 + 10 * (nm x1 + 10 * (nm x2 + 10 * (nm x3 + 10 * (nm (f u) + 10 * nm (f v)))))
 else 999999
private def bf (p : Fin 10 → Fin 10) : ℕ := dY (p 8).1 (p 9).1 (cC p 8) (cC p 9)
 (fun z => if hz : z < 10 then (p ⟨z, hz⟩).1 else 0)
private theorem dM (a : Fin 7) (g : Perm (Fin 10)) : cj ⇑(aj a 0 * g * (aj a 0)⁻¹) = cj ⇑g := by
 have hσ_ex:∃l : Perm (Fin 10),l=aj a 0∧(l 8=8∧l 9=9∧l 0=0∧l.symm 8=8∧l.symm 9=9∧l.symm 0=0) ∧
   (∀x:Fin 10,x.1<8→(l x).1=aq (a.1+1) x.1) ∧
   (∀x:Fin 10,¬x.1<8→(l x).1=x.1) :=
  ⟨aj a 0,rfl,b4 a,fun x hx=>by
    change(if h:x.1<8 then _ else x).1 = _;rw[dif_pos hx];exact Nat.xor_zero _,
   fun x hx=>by change(if h:x.1<8 then _ else x).1 = _;rw[dif_neg hx]⟩
 rcases hσ_ex with⟨l,hσ_def,hσ_fix,hσ_lt,hσ_ge⟩
 rw[←hσ_def];have happ:∀x:Fin 10,(l*g*l⁻¹) x=l (g (l.symm x)):=fun _ => rfl
 have hinv8:cC ⇑(l*g*l⁻¹) 8=(l (g.symm 8)).1:=(bm (l*g*l⁻¹) 8).trans
  (congrArg Fin.val ((l*g*l⁻¹).injective (by
   rw[apply_symm_apply,happ,l.symm_apply_apply,g.apply_symm_apply,hσ_fix.1])))
 have hP:∀w:Fin 10,(1≤(l w).1 && (l w).1≤7)=(1≤w.1 && w.1≤7):=fun w=>by
  apply Bool.eq_iff_iff.mpr;simp only[Bool.and_eq_true,decide_eq_true_eq]
  by_cases hw:w.1<8
  · by_cases h0:w.1=0
    · rw[show w=0 from Fin.ext h0,hσ_fix.2.2.1]
    · have hpos:1≤w.1∧w.1≤7:=by omega
      have hsw:1≤(l w).1∧(l w).1≤7:=by
       rw[hσ_lt w hw]
       simpa only[show w.1-1+1=w.1 from by omega] using
        cx.2 a ⟨w.1-1,by omega⟩
      exact⟨fun _ => hpos,fun _ => hsw⟩
  · rw[hσ_ge w hw]
 unfold cj;rw[happ 8,hσ_fix.2.2.2.1,happ 9,hσ_fix.2.2.2.2.1,happ 0,hσ_fix.2.2.2.2.2,hinv8,bm g 8]
 unfold dX
 rcases dz (fun z=>1≤z && z≤7) (fun z=>1≤z && z≤7) l hP 0
  (g 8) (g 9) (g 0) (g.symm 8)with⟨e1,e2⟩|⟨wu,hwu,e1,e2⟩
 · dsimp only;rw[e1,e2];rfl
 · have hwu':1≤wu.1∧wu.1≤7:=by
     simpa only[Bool.and_eq_true,decide_eq_true_eq] using hwu
   have hsu':1≤(l wu).1∧(l wu).1≤7:=by
    simpa only[Bool.and_eq_true,decide_eq_true_eq] using(hP wu).trans hwu
   dsimp only;rw[e1,e2,if_pos hsu',if_pos hwu']
   have hf:(if hz:(l wu).1<10 then((l*g*l⁻¹) ⟨(l wu).1,hz⟩).1 else 0)=(l (g wu)).1:=by
    rw[dif_pos (l wu).2,happ,l.symm_apply_apply]
   have hg':(if hz:wu.1<10 then(g ⟨wu.1,hz⟩).1 else 0)=(g wu).1:=dif_pos wu.2
   have hsc:∀w:Fin 10,(if 8≤(l w).1 then(l w).1 else aq (b3 (l wu).1) (l w).1) =
     (if 8≤w.1 then w.1 else aq (b3 wu.1) w.1):=fun w=>by
    by_cases h8:8≤w.1
    · rw[hσ_ge w (by omega),if_pos h8,if_pos h8]
    · have hlt:w.1<8:=by omega
      rw[hσ_lt wu (by omega),hσ_lt w hlt,
        if_neg (not_le_of_gt (ao.1 _ (by omega) w.1 hlt).1),if_neg h8]
      simpa only[show wu.1-1+1=wu.1 from by omega] using
       cx.1 a ⟨wu.1-1,by omega⟩ ⟨w.1,hlt⟩
   rw[hf,hg',hsc (g 8),hsc (g 9),hsc (g 0),hsc (g.symm 8),hsc (g wu)]
private theorem cH (a : Fin 7) (b : Fin 8) (g : Perm (Fin 10)) :
    bf ⇑(aj a b * g * (aj a b)⁻¹) = bf ⇑g := by
  have hσ_ex:∃l : Perm (Fin 10),l=aj a b∧(∀w:Fin 10,w.1<8→(l w).1=((aq (a.1+1) w.1)^^^b.1)) ∧
      (∀w:Fin 10,¬w.1<8→(l w).1=w.1) :=
    ⟨aj a b,rfl,fun w hw=>by change(if h:w.1<8 then _ else w).1 = _;rw[dif_pos hw],
      fun w hw=>by change(if h:w.1<8 then _ else w).1 = _;rw[dif_neg hw]⟩
  rcases hσ_ex with⟨l,hσ_def,hσ_lt,hσ_ge⟩
  rw[←hσ_def];have h8f:l 8=8:=Fin.ext (hσ_ge 8 (by omega))
  have h9f:l 9=9:=Fin.ext (hσ_ge 9 (by omega))
  have Y:l.symm 8=8:=l.injective ((l.apply_symm_apply 8).trans h8f.symm)
  have o:l.symm 9=9:=l.injective ((l.apply_symm_apply 9).trans h9f.symm)
  have happ:∀x:Fin 10,(l*g*l⁻¹) x=l (g (l.symm x)):=fun _ => rfl
  have hx2:cC ⇑(l*g*l⁻¹) 8=(l (g.symm 8)).1:=(bm (l*g*l⁻¹) 8).trans
    (congrArg Fin.val ((l*g*l⁻¹).injective (by
      rw[apply_symm_apply,happ,l.symm_apply_apply,g.apply_symm_apply,h8f])))
  have hx3:cC ⇑(l*g*l⁻¹) 9=(l (g.symm 9)).1:=(bm (l*g*l⁻¹) 9).trans
    (congrArg Fin.val ((l*g*l⁻¹).injective (by
      rw[apply_symm_apply,happ,l.symm_apply_apply,g.apply_symm_apply,h9f])))
  have hlt8:∀w:Fin 10,(l w).1<8↔w.1<8:=fun w=>by
    by_cases hw:w.1<8
    · rw[hσ_lt w hw]
      exact⟨fun _ => hw,fun _ => (ao.1 _ (ao.1 _ (by omega) w.1 hw).1 b.1 b.2).2⟩
    · rw[hσ_ge w hw]
  have hP1:∀w:Fin 10,Nat.blt (l w).1 8=Nat.blt w.1 8 :=
    fun w=>Bool.eq_iff_iff.mpr (by simp only[Nat.blt_eq,hlt8])
  unfold bf;rw[happ 8,Y,happ 9,o,hx2,hx3,bm g 8,bm g 9];unfold dY
  rcases dz (fun z=>Nat.blt z 8) (fun z=>Nat.blt z 8) l hP1 10
      (g 8) (g 9) (g.symm 8) (g.symm 9) with
    ⟨e1,e2⟩|⟨wu,hwu,e1,e2⟩
  · dsimp only;rw[e1,e2];rfl
  · have hwu8:wu.1<8:=Nat.blt_eq.mp hwu
    have hP2:∀w:Fin 10,(Nat.blt (l w).1 8 && !((l w).1 == (l wu).1)) =
        (Nat.blt w.1 8 && !(w.1 == wu.1)):=fun w=>Bool.eq_iff_iff.mpr (by
      simp only[Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',beq_eq_false_iff_ne,
        ne_eq,hlt8,←Fin.ext_iff,l.injective.eq_iff])
    dsimp only;rw[e1,e2]
    rcases dz (fun z=>Nat.blt z 8 && !(z == (l wu).1))
        (fun z=>Nat.blt z 8 && !(z == wu.1)) l hP2 10 (g 8) (g 9) (g.symm 8) (g.symm 9) with
      ⟨f1,f2⟩|⟨wv,hwv,f1,f2⟩
    · rw[f1,f2,if_neg (by omega),if_neg (by omega)]
    · have hwv':wv.1<8∧wv.1≠wu.1:=by
        simpa only[Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',
          beq_eq_false_iff_ne,ne_eq] using hwv
      rcases hwv' with⟨Z,d9⟩
      rw[f1,f2,if_pos (show(l wu).1<8∧(l wv).1<8 from⟨(hlt8 wu).mpr hwu8,(hlt8 wv).mpr Z⟩),
        if_pos (show wu.1<8∧wv.1<8 from⟨hwu8,Z⟩),
        dif_pos (l wu).2,dif_pos (l wv).2,dif_pos wu.2,dif_pos wv.2,
        happ,l.symm_apply_apply,happ,l.symm_apply_apply]
      have hxc:∀x y:Fin 10,x.1<8→y.1<8 →
          ((l x).1^^^(l y).1)=aq (a.1+1) (x.1^^^y.1):=fun x y hx hy=>by
        rw[hσ_lt x hx,hσ_lt y hy,ao.2.2.1 a x.1 hx y.1 hy]
        set p:=aq (a.1+1) x.1;set q:=aq (a.1+1) y.1
        rw[Nat.xor_assoc,←Nat.xor_assoc b.1 q b.1,Nat.xor_comm b.1 q,
          Nat.xor_assoc q b.1 b.1,Nat.xor_self,Nat.xor_zero]
      have hd8:(wu.1^^^wv.1)<8:=(ao.1 wu.1 hwu8 wv.1 Z).2
      have hd0:(wu.1^^^wv.1)≠0:=fun e=>d9 (by
        have h1:=congrArg (wu.1 ^^^ ·) e
        rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero]at h1;exact h1)
      have hnm:∀w:Fin 10,(if 8≤(l w).1 then(l w).1
           else aq (b3 ((l wu).1^^^(l wv).1)) ((l w).1^^^(l wu).1)) =
          (if 8≤w.1 then w.1 else aq (b3 (wu.1^^^wv.1)) (w.1^^^wu.1)):=fun w=>by
        by_cases h8:8≤w.1
        · rw[hσ_ge w (by omega),if_pos h8,if_pos h8]
        · have hw8:w.1<8:=by omega
          rw[if_neg (show ¬8≤(l w).1 from not_le_of_gt ((hlt8 w).mpr hw8)),if_neg h8,
            hxc wu wv hwu8 Z,hxc w wu hw8 hwu8]
          simpa only[show(wu.1^^^wv.1)-1+1=(wu.1^^^wv.1)from by omega] using
            cx.1 a ⟨(wu.1^^^wv.1)-1,by omega⟩
              ⟨w.1^^^wu.1,(ao.1 w.1 hw8 wu.1 hwu8).2⟩
      rw[hnm (g 8),hnm (g 9),hnm (g.symm 8),hnm (g.symm 9),hnm (g wu),hnm (g wv)]
private def di : Fin 10 → ℕ
 | 0 => 2 | 1 => 7 | 2 => 6 | 3 => 3 | 4 => 8 | 5 => 1 | 6 => 9 | 7 => 0 | 8 => 4 | 9 => 5
private def bg : ZMod 10 ≃ Fin 10 where
 toFun i := match i.val % 10 with
  | 0 => 7 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 8 | 5 => 9 | 6 => 2 | 7 => 1 | 8 => 4 | _ => 6
 invFun x := (di x : ZMod 10)
 left_inv i := by
  have:=i.val_lt
  rcases(by omega:i.val=0∨i.val=1∨i.val=2∨i.val=3∨i.val=4 ∨
   i.val=5∨i.val=6∨i.val=7∨i.val=8∨i.val=9) with
   h|h|h|h|h|h|h|h|h|h<;>apply val_injective 10 <;>
   simp only[h,di]<;>rfl
 right_inv x:=by fin_cases x<;>rfl
private def dj : Fin 10 → ℕ
 | 0 => 6 | 1 => 3 | 2 => 7 | 3 => 5 | 4 => 4 | 5 => 1 | 6 => 8 | 7 => 9 | 8 => 0 | 9 => 2
private def bQ : ZMod 10 ≃ Fin 10 where
 toFun i := match i.val % 10 with
  | 0 => 8 | 1 => 5 | 2 => 9 | 3 => 1 | 4 => 4 | 5 => 3 | 6 => 0 | 7 => 2 | 8 => 6 | _ => 7
 invFun x := (dj x : ZMod 10)
 left_inv i := by
  have:=i.val_lt
  rcases(by omega:i.val=0∨i.val=1∨i.val=2∨i.val=3∨i.val=4 ∨
   i.val=5∨i.val=6∨i.val=7∨i.val=8∨i.val=9) with
   h|h|h|h|h|h|h|h|h|h<;>apply val_injective 10 <;>
   simp only[h,dj]<;>rfl
 right_inv x:=by fin_cases x<;>rfl
private def dN : Perm (Fin 10) where
 toFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8
 invFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8
 left_inv x := by fin_cases x <;> rfl
 right_inv x:=by fin_cases x<;>rfl
private def c6 : Perm (Fin 10) where
 toFun | 0 => 8 | 1 => 9 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 0 | 9 => 1
 invFun | 0 => 8 | 1 => 9 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 0 | 9 => 1
 left_inv x := by fin_cases x <;> rfl
 right_inv x:=by fin_cases x<;>rfl
private def ce (cyc : ZMod 10 ≃ Fin 10) (k : Fin 20) (x : Fin 10) : Fin 10 :=
 if k.1 < 10 then ak cyc (false, (k.1 : ZMod 10)) x
 else ak cyc (true, ((k.1 - 10 : ℕ) : ZMod 10)) x
private def aG (cyc : ZMod 10 ≃ Fin 10) (k : Fin 20) : Perm (Fin 10) :=
 if k.1 < 10 then ak cyc (false, (k.1 : ZMod 10))
 else ak cyc (true, ((k.1 - 10 : ℕ) : ZMod 10))
private def dZ (m : ℕ) : Fin 10 :=
 match m % 10 with
 | 0 => 7 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 8 | 5 => 9 | 6 => 2 | 7 => 1 | 8 => 4 | _ => 6
private def d0 (m : ℕ) : Fin 10 :=
 match m % 10 with
 | 0 => 8 | 1 => 5 | 2 => 9 | 3 => 1 | 4 => 4 | 5 => 3 | 6 => 0 | 7 => 2 | 8 => 6 | _ => 7
private theorem dd (k : Fin 20) : ce bg k = fun x => dZ
   (if k.1 < 10 then k.1 + di x else 10 + (k.1 - 10) - di x) := by
 have hc:∀m:ℕ,bg (m:ZMod 10)=dZ m:=fun m=>by dsimp only[bg,dZ,coe_fn_mk];rw[val_natCast,Nat.mod_mod]
 funext x;rw[←hc];dsimp only[ce]
 have hp:di x<10:=by fin_cases x<;>norm_num[di]
 by_cases hk:k.1<10
 · simp only[hk,↓reduceIte,ak,ah,Bool.false_eq_true,trans_apply,Equiv.coe_addLeft,Nat.cast_add];rfl
 · simp only[hk,↓reduceIte,ak,ah,trans_apply,coe_fn_mk,
    Nat.cast_sub (by omega:di x≤10+(k.1-10)),Nat.cast_add,natCast_self,
    zero_add];rfl
private theorem dR (k : Fin 20) : ce bQ k = fun x => d0
   (if k.1 < 10 then k.1 + dj x else 10 + (k.1 - 10) - dj x) := by
 have hc:∀m:ℕ,bQ (m:ZMod 10)=d0 m:=fun m=>by dsimp only[bQ,d0,coe_fn_mk];rw[val_natCast,Nat.mod_mod]
 funext x;rw[←hc];dsimp only[ce]
 have hp:dj x<10:=by fin_cases x<;>norm_num[dj]
 by_cases hk:k.1<10
 · simp only[hk,↓reduceIte,ak,ah,Bool.false_eq_true,trans_apply,Equiv.coe_addLeft,Nat.cast_add];rfl
 · simp only[hk,↓reduceIte,ak,ah,trans_apply,coe_fn_mk,
    Nat.cast_sub (by omega:dj x≤10+(k.1-10)),Nat.cast_add,natCast_self,
    zero_add];rfl
private def dk (i : Fin 18) : ℕ :=
 match i.1 with
 | 0 => 54419 | 1 => 20851 | 2 => 75941 | 3 => 3541 | 4 => 81321 | 5 => 36621
 | 6 => 32701 | 7 => 37410 | 8 => 9381 | 9 => 81291 | 10 => 81621 | 11 => 81371
 | 12 => 81471 | 13 => 81051 | 14 => 81651 | 15 => 90810 | 16 => 81901 | _ => 98718
private def cU (i : Fin 19) : ℕ :=
 match i.1 with
 | 0 => 859190 | 1 => 921610 | 2 => 878109 | 3 => 961980 | 4 => 234710 | 5 => 911808
 | 6 => 246310 | 7 => 366410 | 8 => 971210 | 9 => 623610 | 10 => 961610 | 11 => 876110
 | 12 => 868109 | 13 => 790210 | 14 => 819190 | 15 => 931808 | 16 => 327610
 | 17 => 971980 | _ => 647510
private def dC (i : Fin 18) : ℕ :=
 match i.1 with
 | 0 => 838109 | 1 => 526710 | 2 => 372310 | 3 => 625410 | 4 => 981010 | 5 => 375410
 | 6 => 622310 | 7 => 346710 | 8 => 931980 | 9 => 999999 | 10 => 981010 | 11 => 981010
 | 12 => 981010 | 13 => 981010 | 14 => 981010 | 15 => 981010 | 16 => 981010 | _ => 999999
private theorem dT : (9 : ℕ).factorial = 362880 := by
 rw[show(9:ℕ)=8+1 from rfl,Nat.factorial_succ,show(8:ℕ)=7+1 from rfl,Nat.factorial_succ,
  show(7:ℕ)=6+1 from rfl,Nat.factorial_succ]
 norm_num[Nat.factorial]
private theorem dA (g : Perm (Fin 10)) (l : bf ⇑g ≠ 999999) :
  ∃ u ∈ [g 8, g 9, g.symm 8, g.symm 9], ∃ v ∈ [g 8, g 9, g.symm 8, g.symm 9],
   u.1 < 8 ∧ v.1 < 8 ∧ u.1 ≠ v.1 := by
 have hmem:∀(P:ℕ→Bool) (w0 w1 w2 w3:Fin 10),cD P 10 w0.1 w1.1 w2.1 w3.1<8 →
   ∃w : Fin 10,w∈[w0,w1,w2,w3]∧P w.1=true ∧ cD P 10 w0.1 w1.1 w2.1 w3.1=w.1:=fun P w0 w1 w2 w3 h=>by
  dsimp only[cD]at h ⊢
  cases c0:P w0.1
  · cases c1:P w1.1
    · cases c2:P w2.1
      · cases c3:P w3.1
        · rw[c0,c1,c2,c3]at h;simp only[Bool.false_eq_true,↓reduceIte]at h;omega
        · exact⟨w3,by simp,c3,rfl⟩
      · exact⟨w2,by simp,c2,rfl⟩
    · exact⟨w1,by simp,c1,rfl⟩
  · exact⟨w0,by simp,c0,rfl⟩
 unfold bf at l;rw[bm g 8,bm g 9]at l;unfold dY at l
 set u0:=cD (fun z=>Nat.blt z 8) 10 (g 8).1 (g 9).1 (g.symm 8).1 (g.symm 9).1
 set v0:=cD (fun z=>Nat.blt z 8 && !(z == u0)) 10 (g 8).1 (g 9).1 (g.symm 8).1 (g.symm 9).1
 have huv:u0<8∧v0<8:=by by_contra hc;exact l (if_neg hc)
 rcases hmem _ (g 8) (g 9) (g.symm 8) (g.symm 9) huv.1 with⟨u,e6,_,o⟩
 rcases hmem _ (g 8) (g 9) (g.symm 8) (g.symm 9) huv.2 with⟨v,Z,Y,d9⟩
 have hne':v.1≠u0:=by
  have h2:=((Bool.and_eq_true _ _).mp Y).2;rwa[Bool.not_eq_true',beq_eq_false_iff_ne]at h2
 exact⟨u,e6,v,Z,o▸huv.1,d9▸huv.2,fun e=>hne' (e.symm.trans o.symm)⟩
private theorem dF : (∀ i : Fin 18, cj ⇑(aG bg ⟨i.1 + 1, by omega⟩) = dk i) ∧
  (∀ i : Fin 18, bf ⇑(aG bg ⟨i.1 + 1, by omega⟩) = dC i) ∧
  (∀ j : Fin 19, bf ⇑(c6 * aG bQ ⟨j.1 + 1, by omega⟩) = cU j) ∧
  Injective dk ∧ Injective cU ∧
  ((∀ j : Fin 19, cU j ≠ 999999 ∧ ∀ i : Fin 18, cU j ≠ dC i) ∧ ∀ i : Fin 18, dk i ≠ 999999) := by
 refine⟨fun i => ?_,fun i => ?_,fun j => ?_,fun i j h => ?_,fun i j h => ?_,
  ⟨fun j => ?_,fun i=>by fin_cases i<;>exact fun k=>by cases k⟩⟩
 · have hc : ⇑(aG bg ⟨i.1+1,by omega⟩)=ce bg ⟨i.1+1,by omega⟩:=by
     funext x;dsimp only[aG,ce];split_ifs<;>rfl
   rw[hc,dd];fin_cases i<;>rfl
 · have hc : ⇑(aG bg ⟨i.1+1,by omega⟩)=ce bg ⟨i.1+1,by omega⟩:=by
     funext x;dsimp only[aG,ce];split_ifs<;>rfl
   rw[hc,dd];fin_cases i<;>rfl
 · have hc : ⇑(c6*aG bQ ⟨j.1+1,by omega⟩) = fun x=>c6 (ce bQ ⟨j.1+1,by omega⟩ x):=by
     funext x;dsimp only[Perm.coe_mul,comp_apply,aG,ce]
     split_ifs<;>rfl
   rw[hc,dR];fin_cases j<;>rfl
 · fin_cases i<;>fin_cases j<;>first|rfl|cases h
 · fin_cases i<;>fin_cases j<;>first|rfl|cases h
 · refine⟨?_,fun i => ?_⟩
   · fin_cases j<;>exact fun h=>by cases h
   · fin_cases j<;>fin_cases i<;>exact fun h=>by cases h
private def dl (t : Fin (7 * (10 - 1))) : Perm (Fin 10) :=
 if h : t.1 < 7 then aj ⟨t.1, h⟩ 0 * dN * (aj ⟨t.1, h⟩ 0)⁻¹
 else aj ⟨(t.1 - 7) / 8, by omega⟩ ⟨(t.1 - 7) % 8, by omega⟩ * c6 *
  (aj ⟨(t.1 - 7) / 8, by omega⟩ ⟨(t.1 - 7) % 8, by omega⟩)⁻¹
private theorem dU : IsQBF 10 7 dl := by
  have hlt_v:∀(a:Fin 7) (b:Fin 8) (x:Fin 10),x.1<8 →
      (aj a b x).1=((aq (a.1+1) x.1)^^^b.1):=fun a b x hx=>by
    change(if h:x.1<8 then _ else x).1 = _;rw[dif_pos hx]
  let M10:Fin (7*(10-1))→Perm (Fin 10):=dl
  let Q8:Fin (1*(8-1))→Perm (Fin 8):=fun d =>
    { toFun:=fun x=>⟨(x.1^^^(d.1+1)),(ao.1 x.1 x.2 _ (by omega)).2⟩
      invFun:=fun x=>⟨(x.1^^^(d.1+1)),(ao.1 x.1 x.2 _ (by omega)).2⟩
      left_inv:=fun x=>Fin.ext (by dsimp only;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero])
      right_inv:=fun x=>Fin.ext (by
        dsimp only;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]) }
  have hx0:∀{x y:Fin 8},x≠y→(x.1^^^y.1)≠0∧(x.1^^^y.1)<8:=fun {x y} h=>⟨fun e=>h (Fin.ext (by
      have:=congrArg (x.1 ^^^ ·) e
      rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero]at this;exact this.symm)),
      (ao.1 x.1 x.2 y.1 y.2).2⟩
  have hx_uniq:∀x y:Fin 8,x≠y→(univ.filter (fun d:Fin (1*(8-1))=>Q8 d x=y)).card=1:=fun x y h=>by
    rcases hx0 h with⟨h0,h8⟩
    rw[card_eq_one];refine⟨⟨(x.1^^^y.1)-1,by omega⟩,?_⟩
    ext d;simp only[Q8,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
    change(x.1^^^(d.1+1))=y.1 ↔ _
    exact⟨fun e=>by
        have:=congrArg (x.1 ^^^ ·) e
        rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]at this;omega,
      fun e=>by
        rw[show d.1+1=(x.1^^^y.1)from by omega,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  have hQ8:IsQBF 8 1 Q8:=⟨fun d x=>⟨fun e=>by
        have h1:(x.1^^^(x.1^^^(d.1+1)))=(x.1^^^x.1):=congrArg (fun z:Fin 8=>x.1^^^z.1) e
        rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]at h1;omega,
      Fin.ext (show((x.1^^^(d.1+1))^^^(d.1+1))=x.1 from by
        rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero])⟩,
     hx_uniq,fun u v w z uv uw _ _ _ _=>by
      have hiff:∀(a b c q:Fin 8) (d:Fin (1*(8-1))),
          (Q8 d a=b∧Q8 d c=q)↔(Q8 d a=b∧(a.1^^^b.1)=(c.1^^^q.1)) :=
        fun a b c q d=>⟨fun⟨e1,e2⟩=>⟨e1,by
            have r1:(a.1^^^(a.1^^^(d.1+1)))=(a.1^^^b.1) :=
              congrArg (a.1 ^^^ ·) (congrArg Fin.val e1)
            have r2:(c.1^^^(c.1^^^(d.1+1)))=(c.1^^^q.1) :=
              congrArg (c.1 ^^^ ·) (congrArg Fin.val e2)
            rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]at r1 r2;exact r1.symm.trans r2⟩,
          fun⟨e1,eq⟩=>⟨e1,Fin.ext (by
            have r1:(a.1^^^(a.1^^^(d.1+1)))=(a.1^^^b.1) :=
              congrArg (a.1 ^^^ ·) (congrArg Fin.val e1)
            rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]at r1
            change(c.1^^^(d.1+1))=q.1
            rw[r1,eq,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor])⟩⟩
      have h4s:∀a b c q:ℕ,(a^^^b)=(c^^^q)→(a^^^c)=(b^^^q):=fun a b c q e=>by
          calc (a^^^c)=(((a^^^b)^^^b)^^^c):=by
                rw[Nat.xor_assoc a b b,Nat.xor_self,Nat.xor_zero]
            _ = (((c^^^q)^^^c)^^^b):=by rw[e,Nat.xor_assoc,Nat.xor_comm b c,←Nat.xor_assoc]
            _ = (b^^^q):=by
                rw[Nat.xor_comm c q,Nat.xor_assoc q c,Nat.xor_self,Nat.xor_zero,Nat.xor_comm]
      have h4:(u.1^^^v.1)=(w.1^^^z.1)↔(u.1^^^w.1)=(v.1^^^z.1):=⟨h4s _ _ _ _,h4s _ _ _ _⟩
      simp only[hiff]
      by_cases he:(u.1^^^v.1)=(w.1^^^z.1)
      · simp only[he,h4.mp he,and_true,hx_uniq u v uv,hx_uniq u w uw]
      · have he':¬(u.1^^^w.1)=(v.1^^^z.1):=fun k=>he (h4.mpr k)
        simp only[he,he',and_false,Finset.filter_false,card_empty]⟩
  let vEq:Fin 8⊕Bool≃Fin 10 :=
    { toFun:=fun z=>match z with
        | inl x=>⟨x.1,by omega⟩|inr false=>8|inr true=>9
      invFun:=fun y=>if h:y.1<8 then inl ⟨y.1,h⟩
        else if y.1=8 then inr false else inr true
      left_inv:=fun z=>by
        rcases z with x|(_|_)
        · simp only[x.2,↓reduceDIte]
        · rfl
        · rfl
      right_inv:=fun y=>by fin_cases y<;>rfl }
  let eI:Fin 63≃Fin (1*(8-1))×Option (Fin 8) :=
    { toFun:=fun t=>if h:t.1<7 then(⟨t.1,h⟩,none)
        else(⟨(t.1-7)/8,by omega⟩,some ⟨(t.1-7) % 8,by omega⟩)
      invFun:=fun p=>match p with
        | (a,none)=>⟨a.1,by omega⟩|(a,some b)=>⟨7+8*a.1+b.1,by omega⟩
      left_inv:=fun t=>by
        by_cases h:t.1<7<;>simp only[h,↓reduceDIte]
        exact Fin.ext (by dsimp only;omega)
      right_inv:=fun p=>by
        rcases p with⟨a,_|b⟩
        · simp only[a.2,↓reduceDIte]
        · simp only[show ¬7+8*a.1+b.1<7 from by omega,↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp only;omega))
            (congrArg some (Fin.ext (by dsimp only;omega))) }
  have hm10a_x:∀y:Fin 8,(dN ⟨y.1,by omega⟩).1=(y.1^^^1):=fun y=>by fin_cases y<;>rfl
  have hm10b_x:∀y:Fin 8,y.1≠0→y.1≠1→(c6 ⟨y.1,by omega⟩).1=(y.1^^^1) :=
    fun y h0 h1=>by fin_cases y<;>first|exact absurd rfl h0|exact absurd rfl h1|rfl
  have hconj_b:∀(a:Fin 7) (b:Fin 8) (z:Fin 8⊕Bool),
      vEq.symm ((aj a b) (c6 ((aj a b).symm (vEq z))))=ae (Q8 ⟨a.1,a.2⟩) (some b) z:=fun a b z=>by
    have ha1:aq (a.1+1) 1=a.1+1:=(ao.2.2.2 a).2.1;have ha0:aq (a.1+1) 0=0:=(ao.2.2.2 a).2.2
    have hb0:(aj a b) 0=vEq (inl b):=Fin.ext (by
      rw[hlt_v a b 0 (by omega)]
      change(aq (a.1+1) 0^^^b.1)=b.1;rw[ha0,Nat.zero_xor])
    have hb1:(aj a b) 1=vEq (inl (Q8 ⟨a.1,a.2⟩ b)):=Fin.ext (by
      rw[hlt_v a b 1 (by omega)]
      change(aq (a.1+1) 1^^^b.1)=(b.1^^^(a.1+1));rw[ha1,Nat.xor_comm])
    rcases z with x|(_|_)
    · by_cases hxb:x=b
      · rw[hxb,←hb0,symm_apply_apply];change vEq.symm ((aj a b) 8) = _;simp only[ae,↓reduceIte];rfl
      · by_cases hxq:x=Q8 ⟨a.1,a.2⟩ b
        · rw[hxq,←hb1,symm_apply_apply]
          have hne:Q8 ⟨a.1,a.2⟩ b≠b:=fun e=>by
            have h1:(b.1^^^(b.1^^^(a.1+1)))=(b.1^^^b.1):=congrArg (fun w:Fin 8=>b.1^^^w.1) e
            rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]at h1;omega
          change vEq.symm ((aj a b) 9) = _;simp only[ae,hne,↓reduceIte];rfl
        · set u:=(aj a b).symm (vEq (inl x))
          have hu8:u.1<8:=by
            have hue:u = if h:(vEq (inl x)).1<8 then
                ⟨aq (b3 (a.1+1)) ((vEq (inl x)).1^^^b.1),Nat.lt_trans (ao.1 _ (ao.2.2.2 a).1 _
                    (ao.1 _ h b.1 b.2).2).1 (by omega)⟩
              else vEq (inl x):=rfl
            have hvx:(vEq (inl x)).1=x.1:=rfl;simp only[hue,hvx,x.2,↓reduceDIte]
            exact(ao.1 _ (ao.2.2.2 a).1 _ (ao.1 x.1 x.2 b.1 b.2).2).1
          have hu0:u.1≠0:=fun e=>hxb (inl.inj (vEq.injective
            (((aj a b).apply_symm_apply _).symm.trans ((congrArg (aj a b) (Fin.ext e)).trans hb0))))
          have hu1:u.1≠1:=fun e=>hxq (inl.inj (vEq.injective
            (((aj a b).apply_symm_apply _).symm.trans ((congrArg (aj a b) (Fin.ext e)).trans hb1))))
          have hmu:c6 u=⟨u.1^^^1,Nat.lt_trans (ao.1 u.1 hu8 1 (by omega)).2 (by omega)⟩ :=
            Fin.ext (hm10b_x ⟨u.1,hu8⟩ hu0 hu1)
          have hau:((aq (a.1+1) u.1)^^^b.1)=x.1:=by
            have:=congrArg Fin.val ((aj a b).apply_symm_apply (vEq (inl x)))
            change(if h:u.1<8 then _ else u).1=x.1 at this
            rwa[dif_pos hu8]at this
          have hres:(aj a b) (c6 u)=vEq (inl (Q8 ⟨a.1,a.2⟩ x)):=Fin.ext (by
            rw[hmu];have hm8:(u.1^^^1)<8:=(ao.1 u.1 hu8 1 (by omega)).2
            have hu1lt:(u.1^^^1)<8:=(ao.1 u.1 hu8 1 (by omega)).2
            rw[hlt_v a b ⟨u.1^^^1,Nat.lt_trans hu1lt (by omega)⟩ hu1lt]
            change(aq (a.1+1) (u.1^^^1)^^^b.1)=(x.1^^^(a.1+1))
            rw[ao.2.2.1 a u.1 hu8 1 (by omega),ha1,←hau];set p:=aq (a.1+1) u.1
            rw[Nat.xor_assoc p (a.1+1) b.1,Nat.xor_comm (a.1+1) b.1,←Nat.xor_assoc p b.1 (a.1+1)])
          rw[hres,vEq.symm_apply_apply];simp only[ae,hxb,hxq,↓reduceIte]
    · change vEq.symm ((aj a b) 0) = _;rw[hb0,vEq.symm_apply_apply];rfl
    · change vEq.symm ((aj a b) 1) = _;rw[hb1,vEq.symm_apply_apply];rfl
  have hmatch:∀t:Fin 63,∀x:Fin 10,
      vEq.symm (M10 t x)=ae (Q8 (eI t).1) (eI t).2 (vEq.symm x):=fun t x=>by
    by_cases ht:t.1<7
    · simp only[M10,dl,eI,ht,↓reduceDIte,coe_fn_mk]
      set a:Fin 7:=⟨t.1,ht⟩
      rcases hzx:vEq.symm x with y|(_|_)
      · have hxy:x=⟨y.1,by omega⟩:=(vEq.apply_symm_apply x).symm.trans (congrArg vEq hzx)
        subst hxy;set u:=(aj a 0).symm ⟨y.1,by omega⟩
        have hu8:u.1<8:=by
          have hue:u = if h:y.1<8 then
              ⟨aq (b3 (a.1+1)) (y.1^^^0),Nat.lt_trans (ao.1 _ (ao.2.2.2 a).1 _
                  (ao.1 y.1 h 0 (by omega)).2).1 (by omega)⟩
            else⟨y.1,by omega⟩:=rfl
          rw[hue,dif_pos y.2]
          exact(ao.1 _ (ao.2.2.2 a).1 _ (ao.1 y.1 y.2 0 (by omega)).2).1
        have hau:aq (a.1+1) u.1=y.1:=by
          have hv:=(hlt_v a 0 u hu8).symm.trans
            (congrArg Fin.val ((aj a 0).apply_symm_apply (⟨y.1,by omega⟩:Fin 10)))
          change(aq (a.1+1) u.1^^^0)=y.1 at hv
          rwa[Nat.xor_zero]at hv
        have hu1_8:(u.1^^^1)<8:=(ao.1 u.1 hu8 1 (by omega)).2
        have hres:(aj a 0) (dN u)=vEq (inl (Q8 ⟨a.1,a.2⟩ y)):=Fin.ext (by
          rw[show dN u=⟨u.1^^^1,by omega⟩ from Fin.ext (hm10a_x ⟨u.1,hu8⟩),
            hlt_v a 0 ⟨u.1^^^1,by omega⟩ hu1_8]
          change(aq (a.1+1) (u.1^^^1)^^^0)=(y.1^^^(a.1+1))
          rw[Nat.xor_zero,ao.2.2.1 a u.1 hu8 1 (by omega),hau,(ao.2.2.2 a).2.1])
        change vEq.symm ((aj a 0) (dN u)) = _;rw[hres,vEq.symm_apply_apply];rfl
      · have hx8:x=8:=(vEq.apply_symm_apply x).symm.trans (congrArg vEq hzx);rw[hx8];rfl
      · have hx9:x=9:=(vEq.apply_symm_apply x).symm.trans (congrArg vEq hzx);rw[hx9];rfl
    · simp only[M10,dl,eI,ht,↓reduceDIte,coe_fn_mk]
      have hb:=hconj_b ⟨(t.1-7)/8,by omega⟩ ⟨(t.1-7) % 8,by omega⟩ (vEq.symm x)
      rw[vEq.apply_symm_apply]at hb;exact hb
  rcases cK (by omega:2≤8) hQ8 with
    ⟨M',idx,vEq',o,_,Z,d9,Y,l⟩
  have hv_eq:vEq'=vEq:=Equiv.ext fun z=>Fin.ext (by
    rcases z with x|(_|_)
    · exact Z x
    · exact d9
    · exact Y)
  have hM_eq:∀t:Fin 63,M10 t=M' (idx (eI t)):=fun t=>Equiv.ext fun x=>vEq.symm.injective (by
      rw[hmatch t x,←hv_eq,←l (eI t) (vEq'.symm x),vEq'.apply_symm_apply])
  let reidx:Fin 63≃Fin (((8-1)*1)*(8+2-1)):=eI.trans idx
  have hcnt:∀P:Perm (Fin 10)→Prop,[DecidablePred P]→(univ.filter (fun t:Fin 63=>P (M10 t))).card =
        (univ.filter (fun t=>P (M' t))).card:=fun P _ =>
    card_bij (fun t _ => reidx t)
      (fun t ht=>mem_filter.mpr ⟨mem_univ _,by
        have h:=(mem_filter.mp ht).2;rwa[hM_eq t]at h⟩)
      (fun _ _ _ _ e=>reidx.injective e)
      (fun t ht=>⟨reidx.symm t,mem_filter.mpr ⟨mem_univ _,by
        rw[hM_eq];change P (M' (reidx (reidx.symm t)))
        rw[reidx.apply_symm_apply];exact(mem_filter.mp ht).2⟩,
        reidx.apply_symm_apply t⟩)
  exact⟨fun t x=>by change M10 t x≠x∧M10 t (M10 t x)=x;rw[hM_eq t];exact o.1 _ x,fun u v h=>by
      change(univ.filter (fun t:Fin 63=>M10 t u=v)).card=7
      exact(hcnt (fun f=>f u=v)).trans (o.2.1 u v h),
    fun u v w z uv uw uz vw vz wz=>by
      change(univ.filter (fun t:Fin 63=>M10 t u=v∧M10 t w=z)).card =
        (univ.filter (fun t:Fin 63=>M10 t u=w∧M10 t v=z)).card
      exact(hcnt (fun f=>f u=v∧f w=z)).trans
        ((o.2.2 u v w z uv uw uz vw vz wz).trans (hcnt (fun f=>f u=w∧f v=z)).symm)⟩
private theorem dL {α β l : Type*} [Fintype α] [Fintype β]
  (f : α → l) (hf : Injective f) (g : β → l) (hg : Injective g)
  (o : ∀ a b, f a ≠ g b) :
  Disjoint (univ.map ⟨f, hf⟩) (univ.map ⟨g, hg⟩) :=
 disjoint_left.mpr fun _ h1 h2 => by
  rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨b, _, e⟩
  exact o a b e.symm
private theorem aR : (∃ V : Finset (Perm (Fin 10)), V.card = 119 * 10 ∧ IsSetURS V) ∧
    (∀ k : ℕ, Odd k → 119 ≤ k → k ≤ 362761 → ∃ A, IsSimpleURS 10 k A) := by
  classical
  rcases dF with⟨ee,eD,e9,eh,ek,e8,eo⟩
  have hz7_fix:∀a₁ a₂ : Fin 7,∀g:Perm (Fin 10),cj g≠999999 →
      aj a₁ 0*g*(aj a₁ 0)⁻¹ = aj a₂ 0*g*(aj a₂ 0)⁻¹ → a₁ = a₂:=by
    intro a₁ a₂ g e7 heq
    have hex:∃w : Fin 10,1≤w.1∧w.1≤7∧(aj a₁ 0) w=(aj a₂ 0) w:=by
      have hpt:∀x:Fin 10,x=8∨x=9∨x=0→(aj a₁ 0) (g x)=(aj a₂ 0) (g x):=by
        intro x hx;have hc:=congrArg (fun p:Perm (Fin 10)=>p x) heq
        change(aj a₁ 0) (g ((aj a₁ 0).symm x))=(aj a₂ 0) (g ((aj a₂ 0).symm x)) at hc
        have hs:∀a:Fin 7,(aj a 0).symm x=x:=fun a=>by
          rcases hx with rfl|rfl|rfl
          · exact(b4 a).2.2.2.1
          · exact(b4 a).2.2.2.2.1
          · exact(b4 a).2.2.2.2.2
        rwa[hs a₁,hs a₂]at hc
      have hpt':(aj a₁ 0) (g.symm 8)=(aj a₂ 0) (g.symm 8):=by
        have hc:=congrArg (fun p:Perm (Fin 10)=>p.symm 8) heq;exact hc
      by_cases c0:1≤(g 8).1∧(g 8).1≤7
      · exact⟨g 8,c0.1,c0.2,hpt 8 (Or.inl rfl)⟩
      · by_cases c1:1≤(g 9).1∧(g 9).1≤7
        · exact⟨g 9,c1.1,c1.2,hpt 9 (Or.inr (Or.inl rfl))⟩
        · by_cases c2:1≤(g 0).1∧(g 0).1≤7
          · exact⟨g 0,c2.1,c2.2,hpt 0 (Or.inr (Or.inr rfl))⟩
          · by_cases c3:1≤(g.symm 8).1∧(g.symm 8).1≤7
            · exact⟨g.symm 8,c3.1,c3.2,hpt'⟩
            · exfalso;apply e7;dsimp only[cj]
              rw[bm g 8];dsimp only[dX,cD]
              simp only[Bool.and_eq_true,decide_eq_true_eq,c0,c1,c2,c3,↓reduceIte];rfl
    rcases hex with⟨w,eP,eO,eM⟩
    have hv:aq (a₁.1+1) w.1=aq (a₂.1+1) w.1:=by
      have h1:=congrArg Fin.val eM;have hlt:w.1<8:=by omega
      have he:∀a:Fin 7,(aj a 0 w).1=aq (a.1+1) w.1:=fun a=>by
        change(if h:w.1<8 then _ else w).1 = _;rw[dif_pos hlt];exact Nat.xor_zero _
      rwa[he a₁,he a₂]at h1
    have hcan7:∀wf:Fin 7,aq (a₁.1+1) (wf.1+1)=aq (a₂.1+1) (wf.1+1)→a₁ = a₂:=fun wf h=>by
      fin_cases wf<;>fin_cases a₁<;>fin_cases a₂<;>first|rfl|cases h
    exact hcan7 ⟨w.1-1,by omega⟩ (by rwa[show w.1-1+1=w.1 from by omega])
  have hagl_fix:∀(q9 qa:Fin 7×Fin 8) (g:Perm (Fin 10)),bf ⇑g≠999999 →
      aj q9.1 q9.2*g*(aj q9.1 q9.2)⁻¹ = aj qa.1 qa.2*g*(aj qa.1 qa.2)⁻¹ →
      q9=qa:=by
    rintro⟨a₁,l⟩ ⟨a₂,o⟩ g e7 heq
    have h4:∀w∈[g 8,g 9,g.symm 8,g.symm 9],aj a₁ l w=aj a₂ o w:=by
      intro w hw;simp only[List.mem_cons,List.not_mem_nil,or_false]at hw
      rcases hw with h|h|h|h<;>rw[h]
      · exact congrArg (fun p:Perm (Fin 10)=>p 8) heq
      · exact congrArg (fun p:Perm (Fin 10)=>p 9) heq
      · exact congrArg (fun p:Perm (Fin 10)=>p.symm 8) heq
      · exact congrArg (fun p:Perm (Fin 10)=>p.symm 9) heq
    rcases dA g e7 with⟨u,eJ,v,eG,eg,eC,eH⟩
    have eu:=h4 u eJ;have ev:=h4 v eG
    have hlt_v:∀(a:Fin 7) (b:Fin 8) (x:Fin 10),x.1<8 →
        (aj a b x).1=((aq (a.1+1) x.1)^^^b.1):=fun a b x hx=>by
      change(if h:x.1<8 then _ else x).1 = _;rw[dif_pos hx]
    have euv:((aj a₁ l u).1^^^(aj a₁ l v).1)=((aj a₂ o u).1^^^(aj a₂ o v).1):=by rw[eu,ev]
    rw[hlt_v a₁ l u eg,hlt_v a₁ l v eC,hlt_v a₂ o u eg,hlt_v a₂ o v eC]at euv
    have hcan:∀a:Fin 7,∀b:Fin 8,((((aq (a.1+1) u.1)^^^b.1))^^^(((aq (a.1+1) v.1)^^^b.1))) =
        aq (a.1+1) ((u.1^^^v.1)):=fun a b=>by
      set p:=aq (a.1+1) u.1;set q:=aq (a.1+1) v.1
      rw[Nat.xor_assoc,←Nat.xor_assoc b.1 q b.1,Nat.xor_comm b.1 q,Nat.xor_assoc q b.1 b.1,
        Nat.xor_self,Nat.xor_zero,←ao.2.2.1 a u.1 eg v.1 eC]
    rw[hcan,hcan]at euv
    have hd0:(u.1^^^v.1)≠0:=fun e=>eH (by
      have:=congrArg (u.1 ^^^ ·) e
      rw[←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero]at this;exact this.symm)
    have hd8:(u.1^^^v.1)<8:=(ao.1 u.1 eg v.1 eC).2
    have ha:a₁ = a₂:=by
      have hcan7:∀df:Fin 7,aq (a₁.1+1) (df.1+1)=aq (a₂.1+1) (df.1+1)→a₁ = a₂:=fun df h=>by
        fin_cases df<;>fin_cases a₁<;>fin_cases a₂<;>first|rfl|cases h
      exact hcan7 ⟨(u.1^^^v.1)-1,by omega⟩ (by rwa[show(u.1^^^v.1)-1+1=(u.1^^^v.1)from by omega])
    subst ha
    have eub:((aq (a₁.1+1) u.1)^^^l.1)=((aq (a₁.1+1) u.1)^^^o.1):=by
      simpa only[hlt_v a₁ l u eg,hlt_v a₁ o u eg] using congrArg Fin.val eu
    have hb:l=o:=Fin.ext (by
      have:=congrArg (aq (a₁.1+1) u.1 ^^^ ·) eub
      rwa[←Nat.xor_assoc,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.zero_xor]at this)
    rw[hb]
  have hex_f:∃(f1 : Fin 7×Fin 18→Perm (Fin 10)) (f2:(Fin 7×Fin 8)×Fin 19→Perm (Fin 10)),
      (∀p,f1 p=aj p.1 0*aG bg ⟨p.2.1+1,by omega⟩*(aj p.1 0)⁻¹) ∧
      (∀q,f2 q=aj q.1.1 q.1.2*(c6*aG bQ ⟨q.2.1+1,by omega⟩) *
        (aj q.1.1 q.1.2)⁻¹):=⟨_,_,fun _ => rfl,fun _ => rfl⟩
  rcases hex_f with⟨f1,f2,e6,d9⟩
  have hf1_inj:Injective f1:=by
    rintro⟨a₁,q7⟩ ⟨a₂,q8⟩ h
    have hp:=congrArg (fun g:Perm (Fin 10)=>cj ⇑g) h;simp only[e6,dM,ee]at hp;rw[e6,e6]at h
    have hi:q7=q8:=eh hp;subst hi;have e7:cj (aG bg ⟨q7.1+1,by omega⟩)≠999999:=by rw[ee];exact eo q7
    rw[hz7_fix a₁ a₂ _ e7 h]
  have hf2_inj:Injective f2:=by
    rintro⟨q9,j1⟩ ⟨qa,j2⟩ h
    have hp:=congrArg (fun g:Perm (Fin 10)=>bf ⇑g) h;simp only[d9,cH,e9]at hp;rw[d9,d9]at h
    have hj:j1=j2:=ek hp;subst hj
    have e7:bf ⇑(c6*aG bQ ⟨j1.1+1,by omega⟩)≠999999:=by rw[e9];exact(e8 j1).1
    rw[hagl_fix q9 qa _ e7 h]
  let V1:Finset (Perm (Fin 10)):=univ.map ⟨f1,hf1_inj⟩
  let V2:Finset (Perm (Fin 10)):=univ.map ⟨f2,hf2_inj⟩
  have hd12:Disjoint V1 V2:=dL f1 hf1_inj f2 hf2_inj fun q9 qb heq=>by
    have hp:bf ⇑(f2 qb)=bf ⇑(f1 q9):=congrArg (fun u:Perm (Fin 10)=>bf ⇑u) heq.symm
    rw[d9,e6,cH,cH q9.1 0,e9,eD]at hp
    exact(e8 qb.2).2 q9.2 hp
  let V:Finset (Perm (Fin 10)):=V1∪V2
  have hVc:V.card=119*10:=by
    rw[card_union_of_disjoint hd12,card_map,card_map]
    simp only[card_univ,Fintype.card_prod,Fintype.card_fin]
  have hconj_URS:∀(σ : Perm (Fin 10)) (S:Finset (Perm (Fin 10))),
      IsSetURS S→IsSetURS (S.map ⟨fun g => σ * g * σ⁻¹,
        fun _ _ e=>mul_left_cancel (mul_right_cancel e)⟩):=by
    intro σ S hS j1 j2 e7 p q
    have hcnt:∀u v:Fin 10,((S.map ⟨fun g => σ * g * σ⁻¹,
          fun _ _ e=>mul_left_cancel (mul_right_cancel e)⟩).filter
            (fun g=>g j1=u∧g j2=v)).card =
        (S.filter (fun g=>g (σ.symm j1) = σ.symm u∧g (σ.symm j2) = σ.symm v)).card:=by
      intro u v
      refine card_bij (fun g _ => σ⁻¹ * g * σ) (fun g hg => ?_) (fun Z _ q0 _ e=>by
          calc Z = σ * (σ⁻¹ * Z * σ) * σ⁻¹:=by group
            _ = σ * (σ⁻¹ * q0 * σ) * σ⁻¹:=by rw[e]
            _ = q0:=by group)
        (fun g hg=>⟨σ * g * σ⁻¹,?_,by group⟩)
      · rcases mem_filter.mp hg with⟨eL,h1,h2⟩
        rcases Finset.mem_map.mp eL with⟨Y,q4,rfl⟩
        change σ⁻¹ * (σ * Y * σ⁻¹) * σ∈_;rw[show σ⁻¹ * (σ * Y * σ⁻¹) * σ = Y from by group]
        refine mem_filter.mpr ⟨q4,σ.injective ?_,σ.injective ?_⟩
        · rw[σ.apply_symm_apply];exact h1
        · rw[σ.apply_symm_apply];exact h2
      · rcases mem_filter.mp hg with⟨eK,h1,h2⟩
        refine mem_filter.mpr ⟨Finset.mem_map.mpr ⟨g,eK,rfl⟩,?_,?_⟩
        · change σ (g (σ.symm j1))=u;rw[h1,σ.apply_symm_apply]
        · change σ (g (σ.symm j2))=v;rw[h2,σ.apply_symm_apply]
    rw[hcnt,hcnt];exact hS _ _ (σ.symm.injective.ne e7) _ _
  have hd10_inj:∀cyc:ZMod 10≃Fin 10,Injective (aG cyc):=by
    intro cyc k₁ k₂ h;have hinj:=a6 (by omega:3≤10) cyc;dsimp only[aG]at h
    by_cases c1:k₁.1<10<;>by_cases c2:k₂.1<10 <;>
      simp only[c1,c2,↓reduceIte]at h
    · have hv:=congrArg ZMod.val (Prod.mk.inj (hinj h)).2
      rw[ZMod.val_natCast_of_lt c1,ZMod.val_natCast_of_lt c2]at hv;exact Fin.ext hv
    · cases(Prod.mk.inj (hinj h)).1
    · cases(Prod.mk.inj (hinj h)).1
    · have hv:=congrArg ZMod.val (Prod.mk.inj (hinj h)).2
      rw[ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)]at hv
      exact Fin.ext (by omega)
  have hd10_set:∀cyc:ZMod 10≃Fin 10,univ.map ⟨aG cyc,hd10_inj cyc⟩ =
        univ.filter (fun g=>g∈al cyc):=fun cyc=>by
    ext g;simp only[Finset.mem_map,mem_univ,true_and,Embedding.coeFn_mk,mem_filter]
    refine⟨fun⟨k,hk⟩=>hk ▸ by
        dsimp only[aG];split_ifs<;>exact⟨_,rfl⟩,
      fun⟨⟨b,a⟩,hg⟩=>hg ▸ by
        have ha:=a.val_lt
        cases b
        · refine⟨⟨a.val,by omega⟩,?_⟩
          simp only[aG,ha,↓reduceIte,natCast_zmod_val]
        · refine⟨⟨a.val+10,by omega⟩,?_⟩
          simp only[aG,show ¬a.val+10<10 from by omega,↓reduceIte,
            add_tsub_cancel_right,natCast_zmod_val]⟩
  have hd10a_0:aG bg 0=1:=by ext x;change(ce bg 0 x).1=x.1;rw[dd];fin_cases x<;>rfl
  have hd10a_19:aG bg 19=dN:=by ext x;change(ce bg 19 x).1=(dN x).1;rw[dd];fin_cases x<;>rfl
  have hd10b_0:aG bQ 0=1:=by ext x;change(ce bQ 0 x).1=x.1;rw[dR];fin_cases x<;>rfl
  let M10:Fin (7*(10-1))→Perm (Fin 10):=dl;have hM10_qbf:IsQBF 10 7 M10:=dU
  have hVS:IsSetURS V:=by
    intro j1 j2 e7 p q
    let Da:Fin 7→Finset (Perm (Fin 10)):=fun a =>
      (univ.map ⟨aG bg,hd10_inj bg⟩).map
        ⟨fun g=>aj a 0*g*(aj a 0)⁻¹,fun _ _ e=>mul_left_cancel (mul_right_cancel e)⟩
    let Cb:Fin 7×Fin 8→Finset (Perm (Fin 10)):=fun⟨a,b⟩ =>
      ((univ.map ⟨aG bQ,hd10_inj bQ⟩).map ⟨fun g=>c6*g,mul_right_injective c6⟩).map
        ⟨fun g=>aj a b*g*(aj a b)⁻¹,fun _ _ e=>mul_left_cancel (mul_right_cancel e)⟩
    have hDa_S:∀a,IsSetURS (Da a):=fun a=>by
      dsimp only[Da];rw[hd10_set];exact hconj_URS _ _ (aH _ (am (by omega) bg).2)
    have hCb_S:∀ab,IsSetURS (Cb ab):=fun⟨a,b⟩=>by
      dsimp only[Cb];rw[hd10_set];exact hconj_URS _ _ (bG c6 _ (am (by omega) bQ).2)
    have hrel:∀u v:Fin 10,(∑a:Fin 7,((Da a).filter (fun g=>g j1=u∧g j2=v)).card) +
          (∑ab:Fin 7×Fin 8,((Cb ab).filter (fun g=>g j1=u∧g j2=v)).card) =
        (V.filter (fun g=>g j1=u∧g j2=v)).card+((if j1=u∧j2=v then 7 else 0) +
            (univ.filter (fun t=>M10 t j1=u∧M10 t j2=v)).card):=by
      intro u v;let P:Perm (Fin 10)→Prop:=fun g=>g j1=u∧g j2=v
      let I:Perm (Fin 10)→ℕ:=fun g=>if P g then 1 else 0
      have hDa_sum:∀a:Fin 7,((Da a).filter P).card =
          I 1+I (aj a 0*dN*(aj a 0)⁻¹)+∑i:Fin 18,I (f1 (a,i)):=fun a=>by
        rw[card_filter,sum_map,sum_map]
        change(∑k:Fin 20,I (aj a 0*aG bg k*(aj a 0)⁻¹)) = _
        rw[Fin.sum_univ_succ,Fin.sum_univ_castSucc,hd10a_0,mul_one,mul_inv_cancel,
          show Fin.succ (Fin.last 18)=(19:Fin 20)from rfl,hd10a_19,
          show(∑i:Fin 18,I (aj a 0*aG bg i.castSucc.succ*(aj a 0)⁻¹)) =
            ∑i:Fin 18,I (f1 (a,i))from sum_congr rfl fun i _ => congrArg I (e6 (a,i)).symm]
        omega
      have hCb_sum:∀ab:Fin 7×Fin 8,((Cb ab).filter P).card=I (aj ab.1 ab.2*c6*(aj ab.1 ab.2)⁻¹) +
            ∑j:Fin 19,I (f2 (ab,j)):=fun⟨a,b⟩=>by
        rw[card_filter,sum_map,sum_map,sum_map]
        change(∑k:Fin 20,I (aj a b*(c6*aG bQ k)*(aj a b)⁻¹)) = _
        rw[Fin.sum_univ_succ,hd10b_0,mul_one,
          show(∑j:Fin 19,I (aj a b*(c6*aG bQ j.succ)*(aj a b)⁻¹)) =
            ∑j:Fin 19,I (f2 ((a,b),j))from sum_congr rfl fun j _ => congrArg I (d9 ((a,b),j)).symm]
      have hV_sum:(V.filter P).card=(∑a:Fin 7,∑i:Fin 18,I (f1 (a,i))) +
            ∑ab:Fin 7×Fin 8,∑j:Fin 19,I (f2 (ab,j)):=by
        rw[filter_union,card_union_of_disjoint (disjoint_filter_filter hd12),
          card_filter,card_filter,sum_map,sum_map,Fintype.sum_prod_type,Fintype.sum_prod_type];rfl
      have hM_sum:(univ.filter (fun t=>P (M10 t))).card=(∑a:Fin 7,I (aj a 0*dN*(aj a 0)⁻¹)) +
            ∑ab:Fin 7×Fin 8,I (aj ab.1 ab.2*c6*(aj ab.1 ab.2)⁻¹):=by
        rw[card_filter];let S1:Finset (Fin (7*(10-1))):=univ.filter (fun t=>t.1<7)
        let S2:Finset (Fin (7*(10-1))):=univ.filter (fun t=>¬t.1<7)
        change(∑t:Fin (7*(10-1)),I (M10 t)) = _
        have hun:(univ:Finset (Fin (7*(10-1))))=S1∪S2:=by
          ext t;simp only[S1,S2,mem_union,mem_filter,mem_univ,
            true_and];exact iff_of_true trivial (Classical.em (t.1<7))
        rw[hun,sum_union (disjoint_left.mpr fun t h1 h2=>by
          have m1:t.1<7:=(mem_filter.mp h1).2;have m2:¬t.1<7:=(mem_filter.mp h2).2
          exact m2 m1)]
        refine congrArg₂ (· + ·) (sum_bij (fun t ht=>(⟨t.1,(mem_filter.mp ht).2⟩:Fin 7))
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
            (fun a _ => ⟨⟨a.1,by omega⟩,mem_filter.mpr ⟨mem_univ _,a.2⟩,rfl⟩)
            (fun t ht=>by
              have h:=(mem_filter.mp ht).2;simp only[M10,dl,h,↓reduceDIte]))
          (sum_bij (fun t ht =>
              have h:=(mem_filter.mp ht).2
              ((⟨(t.1-7)/8,by omega⟩,⟨(t.1-7) % 8,by omega⟩):Fin 7×Fin 8))
            (fun _ _ => mem_univ _)
            (fun qc q5 qd q6 e=>by
              have c1:=(mem_filter.mp q5).2;have c2:=(mem_filter.mp q6).2
              have q1:=congrArg (fun p:Fin 7×Fin 8=>p.1.1) e
              have r1:=congrArg (fun p:Fin 7×Fin 8=>p.2.1) e
              dsimp only at q1 r1;exact Fin.ext (by omega))
            (fun⟨a,b⟩ _ => ⟨⟨7+8*a.1+b.1,by omega⟩,mem_filter.mpr
                ⟨mem_univ _,show ¬7+8*a.1+b.1<7 from by omega⟩,
              Prod.ext (Fin.ext (by dsimp only;omega)) (Fin.ext (by dsimp only;omega))⟩)
            (fun t ht=>by
              have h:=(mem_filter.mp ht).2;simp only[M10,dl,h,↓reduceDIte]))
      have hI1:(∑_a:Fin 7,I 1) = if j1=u∧j2=v then 7 else 0:=by
        rw[sum_const,smul_eq_mul,card_fin];dsimp only[I,P];change 7*(if j1=u∧j2=v then 1 else 0) = _
        split_ifs<;>omega
      have sA:(∑a:Fin 7,((Da a).filter P).card)=(if j1=u∧j2=v then 7 else 0) +
            (∑a:Fin 7,I (aj a 0*dN*(aj a 0)⁻¹))+∑a:Fin 7,∑i:Fin 18,I (f1 (a,i)):=by
        rw[sum_congr rfl fun a _ => hDa_sum a,sum_add_distrib,sum_add_distrib,hI1]
      have sB:(∑ab:Fin 7×Fin 8,((Cb ab).filter P).card) =
          (∑ab:Fin 7×Fin 8,I (aj ab.1 ab.2*c6*(aj ab.1 ab.2)⁻¹)) +
            ∑ab:Fin 7×Fin 8,∑j:Fin 19,I (f2 (ab,j)):=by
        rw[sum_congr rfl fun ab _ => hCb_sum ab,sum_add_distrib]
      change(∑a:Fin 7,((Da a).filter P).card)+(∑ab:Fin 7×Fin 8,((Cb ab).filter P).card) =
        (V.filter P).card+((if j1=u∧j2=v then 7 else 0)+(univ.filter (fun t=>P (M10 t))).card)
      omega
    have e1:=hrel p q;have e2:=hrel q p
    have e3:(∑a:Fin 7,((Da a).filter (fun g=>g j1=p∧g j2=q)).card) =
        ∑a:Fin 7,((Da a).filter (fun g=>g j1=q∧g j2=p)).card :=
      sum_congr rfl fun a _ => hDa_S a j1 j2 e7 p q
    have e4:(∑ab:Fin 7×Fin 8,((Cb ab).filter (fun g=>g j1=p∧g j2=q)).card) =
        ∑ab:Fin 7×Fin 8,((Cb ab).filter (fun g=>g j1=q∧g j2=p)).card :=
      sum_congr rfl fun ab _ => hCb_S ab j1 j2 e7 p q
    have e5:=cw hM10_qbf e7 p q;omega
  refine⟨⟨V,hVc,hVS⟩,fun k eF eQ eR => ?_⟩
  rcases be (by omega:3≤10)with⟨F,eN,_,et,ef⟩
  have hfree:=bL V F ef;have h9fac:(10-1).factorial=362880:=by norm_num[Nat.factorial]
  rw[eN,h9fac,hVc]at hfree
  by_cases hmid:k≤360619
  · have h9d:362880/2=181440:=by norm_num
    have ht:(k-119)/2≤(F.filter (fun C=>Disjoint C V)).card:=by omega
    rcases aB hVc hVS et ef ht with⟨W,ew,eE⟩
    rw[show 119+2*((k-119)/2)=k from by obtain⟨u,rfl⟩:=eF;omega]at ew;exact ar (by omega) ew eE
  · let k':=362880-k
    have ht:(k'-119)/2≤(F.filter (fun C=>Disjoint C V)).card:=by omega
    rcases aB hVc hVS et ef ht with⟨W,ew,eE⟩
    rw[show 119+2*((k'-119)/2)=k' from by obtain⟨u,rfl⟩:=eF;omega]at ew
    have hc:=(simpleURS_duality_even_and_pow2_iff.2.1 10 k' (by omega)
      (by rw[h9fac];omega)).mp (ar (by omega) ew eE)
    rwa[h9fac,show 362880-k'=k from by omega]at hc
private theorem cf (m : ℕ) (hm : 6 ≤ m) :
  (4 * (2 * m) - 2) * ((2 * (2 * m) - 1) * qbfBinBound (2 * m)) ≤ (2 * m - 1).factorial := by
 have hlt:qbfBinBound (2*m)≤2^m:=le_of_lt (by
  simpa only[show 2*m/2=m from by omega] using
   aD (2*m) (by omega) ⟨m,by omega⟩)
 refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlt)) ?_
 have hind:∀t:ℕ,(4*(2*(6+t))-2)*((2*(2*(6+t))-1)*2^(6+t))≤(2*(6+t)-1).factorial:=by
  intro t;induction t with
  | zero=>norm_num[Nat.factorial]
  | succ t ih =>
   set u:=6+t
   rw[show 6+(t+1)=u+1 from by omega,
    show 2*(u+1)-1=(2*u-1)+2 from by omega,
    Nat.factorial_succ,Nat.factorial_succ,pow_succ]
   have hpoly:(4*(2*(u+1))-2)*(2*(2*(u+1))-1)*2 ≤
     ((2*u-1+1+1)*(2*u-1+1))*((4*(2*u)-2)*(2*(2*u)-1)):=by
    rw[show 4*(2*(u+1))-2=54+8*t from by omega,
     show 2*(2*(u+1))-1=27+4*t from by omega,
     show 2*u-1=11+2*t from by omega,
     show 4*(2*u)-2=46+8*t from by omega,
     show 2*(2*u)-1=23+4*t from by omega]
    nlinarith only[Nat.zero_le t,sq_nonneg t,sq_nonneg (t^2)]
   calc (4*(2*(u+1))-2)*((2*(2*(u+1))-1)*(2^u*2))
       = ((4*(2*(u+1))-2)*(2*(2*(u+1))-1)*2)*2^u:=by ring
     _ ≤ (((2*u-1+1+1)*(2*u-1+1))*((4*(2*u)-2)*(2*(2*u)-1)))*2^u:=Nat.mul_le_mul_right _ hpoly
     _ = (2*u-1+1+1)*((2*u-1+1)*((4*(2*u)-2)*((2*(2*u)-1)*2^u))):=by ring
     _ ≤ (2*u-1+1+1)*((2*u-1+1)*(2*u-1).factorial) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hm
 exact hind t
private theorem cN (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
  (2 * n - 1) * qbfMulBound n ≤ (2 * n - 1) * qbfBinBound n ∧
  (2 * n - 1) * qbfBinBound n < 2 ^ n ∧
  (2 * n - 1) * qbfBinBound n < 2 ^ ((Nat.log 2 n + 3).choose 2 - 3) := by
 refine⟨Nat.mul_le_mul_left _ (ag n hn he).2.1,?_,?_⟩
 · obtain⟨m,rfl⟩:=he
   have hm1:1≤m:=by omega
   rw[show m+m=2*m from(two_mul m).symm]
   by_cases hm3:m≤3
   · rcases(by omega:m=1∨m=2∨m=3)with rfl|rfl|rfl
     · rw[af le_rfl];norm_num
     · rw[show 2*2=4*1 from rfl,ad le_rfl,af le_rfl];norm_num
     · rw[show 2*3=4*1+2 from rfl,aa le_rfl,af le_rfl];norm_num
   · have hlt:qbfBinBound (2*m)<2^m:=by
       simpa only[show 2*m/2=m from by omega] using
        aD (2*m) (by omega) ⟨m,by omega⟩
     have hlin:4*m-1≤2^m:=by
      have hl:∀t:ℕ,4*(4+t)-1≤2^(4+t):=fun t=>by
       induction t with
       | zero=>norm_num
       | succ t ih =>
        have h4:4≤2^(4+t) :=
         le_trans (by norm_num:4≤2^2) (Nat.pow_le_pow_right (by omega) (by omega))
        calc 4*(4+(t+1))-1=(4*(4+t)-1)+4:=by omega
          _ ≤ 2^(4+t)+2^(4+t):=Nat.add_le_add ih h4
          _ = 2^(4+(t+1)):=by rw[show 4+(t+1)=(4+t)+1 from by omega,pow_succ];ring
      obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 4≤m from by omega)
      exact hl t
     rw[show 2*(2*m)-1=4*m-1 from by omega,
      show 2*m=m+m from two_mul m,pow_add]
     exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hlin)
      (Nat.mul_lt_mul_of_pos_left (by rwa[←two_mul]) (Nat.two_pow_pos m))
 · set L:=Nat.log 2 n
   have hL1:1≤L:=Nat.le_log_of_pow_le (by omega) (by omega)
   have hqp:qbfBinBound n≤2^((L+2).choose 2-3):=br n hn he
   have hn_lt:n<2^(L+1):=Nat.lt_pow_succ_log_self (by omega) n
   have h2n_lt:2*n-1<2^(L+2):=by rw[pow_succ];omega
   have hch:(L+3).choose 2-3=(L+2)+((L+2).choose 2-3):=by
    have c1:(L+3).choose 2=(L+2)+(L+2).choose 2:=by
     simpa only[Nat.choose_one_right] using Nat.choose_succ_succ (L+2) 1
    have c2:3≤(L+2).choose 2:=by
     calc 3=(3:ℕ).choose 2:=by norm_num
       _ ≤ (L+2).choose 2:=Nat.choose_le_choose 2 (by omega)
    omega
   rw[hch,pow_add]
   exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hqp)
    (Nat.mul_lt_mul_of_pos_right h2n_lt (Nat.two_pow_pos _))
private theorem a3 (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
  ∀ k : ℕ, Odd k → (2 * n - 1) * qbfMulBound n ≤ k →
   k ≤ (n - 1).factorial - (2 * n - 1) * qbfMulBound n →
   ∃ A : Fin (k * n) → Fin n → Fin n, IsSimpleURS n k A := by
 intro k o e8 Y
 by_cases hn6:n=6
 · subst hn6
   have hm:qbfMulBound 6 ≥ 1:=Odd.pos (ag 6 (by omega) ⟨3,rfl⟩).1
   have hf:(6-1).factorial=120:=by norm_num[Nat.factorial]
   exact aQ.2 k o (by omega) (by rw[hf]at Y;omega)
 · by_cases hn8:n=8
   · subst hn8
     have hle:k≤(2^3-1).factorial:=Y.trans (Nat.sub_le _ _)
     exact(simpleURS_duality_even_and_pow2_iff.2.2.2 3 k (Odd.pos o)).mpr hle
   · by_cases hn10:n=10
     · subst hn10
       have h10:qbfMulBound 10=7:=by
        rw[bE (by omega)]
        have hemp:(Icc 2 (10-2)).filter (fun d=>Even d∧d∣10∧Even (10/d)) = ∅ :=
         Finset.filter_eq_empty_iff.mpr fun d hd ⟨⟨u,hu⟩,hdvd,⟨v,hv⟩⟩=>by
          rcases mem_Icc.mp hd with⟨d1,d2⟩
          rcases(by omega:d=2∨d=4∨d=6∨d=8)with rfl|rfl|rfl|rfl <;>
           omega
        dsimp only[aZ];rw[hemp];simp only[Finset.fold_empty]
        have h8:qbfMulBound 8=1:=by
         have:=(ag 8 (by omega) ⟨4,rfl⟩).2.1
         have:=Odd.pos (ag 8 (by omega) ⟨4,rfl⟩).1
         have hb8:qbfBinBound 8=1:=aX 3 (by omega);omega
        rw[h8,mul_one]
       rw[h10]at e8 Y;rw[dT]at Y;exact aR.2 k o (by omega) (by omega)
     · obtain⟨m',rfl⟩:=he
       let m:=m';have hm6:6≤m:=by omega
       have hnm:m'+m'=2*m:=(two_mul m).symm;rw[hnm]at e8 Y ⊢
       rcases ag (2*m) (by omega) ⟨m,by omega⟩ with
         ⟨hod_r,hle_bin,⟨M,hM⟩⟩
       rcases dp hm6 (Odd.pos hod_r) hM (c5 m hm6) with
        ⟨V,e7,e9⟩
       set k₀ := (2*(2*m)-1)*qbfMulBound (2*m);have hod_k0:Odd k₀ := Odd.mul ⟨2*m-1,by omega⟩ hod_r
       rcases be (by omega:3≤2*m)with⟨F,ef,ee,Z,l⟩
       have hfree:=bL V F l;rw[e7]at hfree
       have hgap:(4*(2*m)-2)*k₀ ≤ (2*m-1).factorial :=
        le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle_bin)) (cf m hm6)
       set fr:=F.card-k₀ * (2*m)
       by_cases hlow:k≤k₀ + 2*fr
       · have ht:(k-k₀)/2≤(F.filter (fun C=>Disjoint C V)).card:=by omega
         rcases aB e7 e9 Z l ht with⟨W,d9,e6⟩
         have heq:k₀ + 2*((k-k₀)/2)=k:=by rcases o with⟨a,rfl⟩;rcases hod_k0 with⟨b,hb⟩;omega
         rw[heq]at d9;exact ar (by omega) d9 e6
       · let k':=(2*m-1).factorial-k
         have hk'le:k'≤k₀ + 2*fr:=by
          have h2fr:2*fr=(2*m-1).factorial-2*(k₀ * (2*m)):=by
           dsimp only[fr];rw[Nat.mul_sub_left_distrib,mul_comm 2 F.card,ee]
          have h8m:4*(k₀ * (2*m))=(4*(2*m)-2)*k₀ + 2*k₀:=by
           rcases m with _|m';· omega
           rw[show 4*(2*(m'+1))-2=8*m'+6 from by omega];ring
          dsimp only[k'];omega
         have hk'lo:k₀ ≤ k':=by omega
         have hev_fac:Even ((2*m-1).factorial):=by
          have h2:2∣(2*m-1).factorial:=Nat.dvd_factorial (by omega) (by omega)
          rcases h2 with⟨c,hc⟩;exact⟨c,by omega⟩
         have hod_k':Odd k':=by
          rcases hev_fac with⟨c,hc⟩;rcases o with⟨a,ha⟩
          exact⟨c-a-1,by omega⟩
         have ht:(k'-k₀)/2≤(F.filter (fun C=>Disjoint C V)).card:=by omega
         rcases aB e7 e9 Z l ht with⟨W,d9,e6⟩
         have heq:k₀ + 2*((k'-k₀)/2)=k':=by rcases hod_k' with⟨a,ha⟩;rcases hod_k0 with⟨b,hb⟩;omega
         rw[heq]at d9
         have hc:=(simpleURS_duality_even_and_pow2_iff.2.1 (2*m) k' (by omega)
           (by omega)).mp (ar (by omega) d9 e6)
         rwa[show(2*m-1).factorial-k'=k from by omega]at hc
private theorem cV (n : ℕ) (hn : 6 ≤ n) (he : Even n) : ∃ V : Finset (Perm (Fin n)),
   V.card = ((2 * n - 1) * qbfBinBound n) * n ∧ IsSetURS V := by
 have hod:Odd ((2*n-1)*qbfBinBound n):=Odd.mul ⟨n-1,by omega⟩ (aV n (by omega) he).1
 have hle:(2*n-1)*qbfMulBound n≤(2*n-1)*qbfBinBound n:=(cN n (by omega) he).1
 have hhi:(2*n-1)*qbfBinBound n≤(n-1).factorial-(2*n-1)*qbfMulBound n:=by
  by_cases h10:n≤10
  · rcases he with⟨m,rfl⟩
    rcases(by omega:m=3∨m=4∨m=5)with rfl|rfl|rfl
    · have hb:qbfBinBound 6=3:=by
        rw[show(6:ℕ)=4*1+2 from rfl,aa le_rfl,af le_rfl]
      have : (2*6-1)*qbfMulBound 6≤33:=by simpa only[hb] using hle
      have hf:(6-1).factorial=120:=by norm_num[Nat.factorial]
      change(2*6-1)*qbfBinBound 6≤(6-1).factorial-(2*6-1)*qbfMulBound 6
      omega
    · have hb:qbfBinBound 8=1:=aX 3 (by omega)
      have : (2*8-1)*qbfMulBound 8≤15:=by simpa only[hb] using hle
      have hf:(8-1).factorial=5040:=by norm_num[Nat.factorial]
      change(2*8-1)*qbfBinBound 8≤(8-1).factorial-(2*8-1)*qbfMulBound 8
      omega
    · have hb:qbfBinBound 10=7:=by
        rw[show(10:ℕ)=4*2+2 from rfl,aa (by omega),
          show 2*2=4*1 from rfl,ad le_rfl,af le_rfl]
      have : (2*10-1)*qbfMulBound 10≤133:=by simpa only[hb] using hle
      change(2*10-1)*qbfBinBound 10≤(9:ℕ).factorial-(2*10-1)*qbfMulBound 10
      rw[hb,dT];omega
  · rcases he with⟨m,rfl⟩
    have hm6:6≤m:=by omega
    have hgap:=cf m hm6;rw[show 2*m=m+m from two_mul m]at hgap
    have h2:2*((2*(m+m)-1)*qbfBinBound (m+m))≤(4*(m+m)-2)*((2*(m+m)-1)*qbfBinBound (m+m)) :=
     Nat.mul_le_mul_right _ (by omega)
    omega
 rcases a3 n hn he _ hod hle hhi with⟨A,hA⟩
 exact bJ hA
end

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
  have hpart1:∀n:ℕ,2≤n→Even n→Odd (minOddURSSimp n)∧(∃A,IsSimpleURS n (minOddURSSimp n) A) ∧
      minOddURS n≤minOddURSSimp n∧minOddURSSimp n≤(2*n-1)*qbfMulBound n ∧
      (2*n-1)*qbfMulBound n≤(2*n-1)*qbfBinBound n ∧
      (2*n-1)*qbfBinBound n<2^n ∧
      (2*n-1)*qbfBinBound n<2^((Nat.log 2 n+3).choose 2-3):=by
    intro n hn he
    rcases cN n hn he with⟨hb1,hb2,hb3⟩
    have hex:∃k : ℕ,Odd k∧k≤(2*n-1)*qbfMulBound n∧∃A,IsSimpleURS n k A:=by
      by_cases hn6:n<6
      · rcases he with⟨m,rfl⟩
        rcases(by omega:m=1∨m=2)with rfl|rfl
        · exact⟨1,odd_one,Nat.mul_pos (by omega) (Odd.pos (ag 2 le_rfl ⟨1,rfl⟩).1),a4 1⟩
        · exact⟨1,odd_one,Nat.mul_pos (by omega) (Odd.pos (ag 4 (by omega) ⟨2,rfl⟩).1),a4 2⟩
      · set k₀ := (2*n-1)*qbfMulBound n
        have hod:Odd k₀ := Odd.mul ⟨n-1,by omega⟩ (ag n hn he).1
        refine⟨k₀,hod,le_rfl,?_⟩
        have hhi:k₀ ≤ (n-1).factorial-k₀:=by
          by_cases h10:n≤10
          · rcases he with⟨m,rfl⟩
            rcases(by omega:m=3∨m=4∨m=5)with rfl|rfl|rfl
            · have : qbfBinBound 6=3:=by
                rw[show(6:ℕ)=4*1+2 from rfl,aa le_rfl,af le_rfl]
              have hf:(6-1).factorial=120:=by norm_num[Nat.factorial]
              change k₀ ≤ (6-1).factorial-k₀;omega
            · have : qbfBinBound 8=1:=aX 3 (by omega)
              have hf:(8-1).factorial=5040:=by norm_num[Nat.factorial]
              change k₀ ≤ (8-1).factorial-k₀;omega
            · have : qbfBinBound 10=7:=by
                rw[show(10:ℕ)=4*2+2 from rfl,aa (by omega),
                  show 2*2=4*1 from rfl,ad le_rfl,af le_rfl]
              have hle':k₀ ≤ 133:=by simpa only[this] using hb1
              change k₀ ≤ (9:ℕ).factorial-k₀;rw[dT];omega
          · rcases he with⟨m,rfl⟩
            have hgap:=cf m (by omega);rw[show 2*m=m+m from two_mul m]at hgap
            have : 2*((2*(m+m)-1)*qbfBinBound (m+m)) ≤
                (4*(m+m)-2)*((2*(m+m)-1)*qbfBinBound (m+m)) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
        exact a3 n (by omega) he k₀ hod le_rfl hhi
    rcases hex with⟨k,hod_k,hkle,hAk⟩
    rcases av hn he hod_k hAk with⟨h1,h2,h3,h4⟩
    exact⟨h1,h2,h3,h4.trans hkle,hb1,hb2,hb3⟩
  have h6:minOddURSSimp 6≤9:=(av (by omega) ⟨3,rfl⟩ ⟨4,by omega⟩
      (aQ.2 9 ⟨4,by omega⟩ le_rfl (by omega))).2.2.2
  have h10:minOddURSSimp 10≤119:=(av (by omega) ⟨5,rfl⟩ ⟨59,by omega⟩
      (aR.2 119 ⟨59,by omega⟩ le_rfl (by omega))).2.2.2
  refine⟨hpart1,a3,⟨aQ.2,h6⟩,⟨aR.2,h10⟩,fun C hC => ?_⟩
  have hlogC:0<Real.log C:=Real.log_pos hC;have ht:=a5 (1/2:ℝ) (by norm_num)
  have hev1:∀ᶠ m:ℕ in Filter.atTop,Real.log (qbfBinBound (2*(m+1)):ℝ)/((2*(m+1):ℝ)^(1/2:ℝ)) <
        Real.log C/2 :=
    (tendsto_order.mp ht).2 _ (half_pos hlogC)
  rcases Filter.eventually_atTop.mp hev1 with⟨M₁,hM₁⟩
  obtain⟨M₂,hM₂⟩:=exists_nat_gt ((4/Real.log C)^2+4)
  refine⟨max (2*(M₁ + 1)) (M₂ + 4),fun n hn he => ?_⟩
  rcases he with⟨m₀,rfl⟩
  have hn4:4≤m₀ + m₀:=by omega
  let m:ℕ:=m₀ - 1;have hnm:m₀ + m₀ = 2*(m+1):=by omega
  rw[hnm]
  set N:ℕ:=2*(m+1)
  have hN_pos:(0:ℝ)<(N:ℝ):=Nat.cast_pos.mpr (by omega);have hm1:M₁ ≤ m:=by omega
  have hN_gt:(4/Real.log C)^2+4<(N:ℝ):=by
    have : (M₂ : ℝ)<(N:ℝ):=Nat.cast_lt.mpr (by omega);linarith only[hM₂,this]
  have hsqrt_pos:0<(N:ℝ)^(1/2:ℝ):=Real.rpow_pos_of_pos hN_pos _
  have hsq_rpow:(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)=(N:ℝ):=by rw[←Real.rpow_add hN_pos];norm_num
  have h1:Real.log (qbfBinBound N:ℝ)≤(Real.log C/2)*(N:ℝ):=by
    have hm':Real.log (qbfBinBound N:ℝ)/((N:ℝ)^(1/2:ℝ))<Real.log C/2:=by
      simpa only[N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hM₁ m hm1
    have hlt:=(div_lt_iff₀ hsqrt_pos).mp hm'
    have hle_s:(N:ℝ)^(1/2:ℝ)≤(N:ℝ):=by
      have h1N:(1:ℝ)≤(N:ℝ):=by exact_mod_cast (show 1≤N from by omega)
      calc (N:ℝ)^(1/2:ℝ)≤(N:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
        _ = (N:ℝ):=Real.rpow_one _
    nlinarith only[hlt,hle_s,hlogC]
  have h2:Real.log ((2*N-1:ℕ):ℝ)≤(Real.log C/2)*(N:ℝ):=by
    have hsr:4/Real.log C<(N:ℝ)^(1/2:ℝ):=by
      have hnn:0≤4/Real.log C:=div_nonneg (by norm_num) (le_of_lt hlogC)
      nlinarith only[hN_gt,hsq_rpow,hsqrt_pos,hnn]
    have hlog2N:Real.log ((2*N-1:ℕ):ℝ)≤2*(N:ℝ)^(1/2:ℝ):=by
      have h2N_le:((2*N-1:ℕ):ℝ)≤2*(N:ℝ):=by
        have h1N:1≤2*N:=by omega
        rw[Nat.cast_sub h1N,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one];linarith
      have hpos1:(0:ℝ)<((2*N-1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
      have hsub:Real.log (N:ℝ)≤2*((N:ℝ)^(1/2:ℝ)-1):=by
        have hlr:Real.log (N:ℝ)=2*Real.log ((N:ℝ)^(1/2:ℝ)):=by rw[Real.log_rpow hN_pos];ring
        rw[hlr];linarith only[Real.log_le_sub_one_of_pos hsqrt_pos]
      have hlog2:Real.log 2≤2:=le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      calc Real.log ((2*N-1:ℕ):ℝ)≤Real.log (2*(N:ℝ)):=Real.log_le_log hpos1 h2N_le
        _ = Real.log 2+Real.log (N:ℝ):=Real.log_mul (by norm_num) (ne_of_gt hN_pos)
        _ ≤ 2*(N:ℝ)^(1/2:ℝ):=by linarith only[hlog2,hsub]
    have hmul:2*(N:ℝ)^(1/2:ℝ)≤(Real.log C/2)*(N:ℝ):=by
      have h4:4<Real.log C*(N:ℝ)^(1/2:ℝ):=by have:=(div_lt_iff₀ hlogC).mp hsr;linarith only[this]
      have hmul':4*(N:ℝ)^(1/2:ℝ)≤Real.log C*((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)):=by
        calc 4*(N:ℝ)^(1/2:ℝ)
            ≤ (Real.log C*(N:ℝ)^(1/2:ℝ))*(N:ℝ)^(1/2:ℝ) :=
              mul_le_mul_of_nonneg_right (le_of_lt h4) (le_of_lt hsqrt_pos)
          _ = Real.log C*((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)):=by ring
      rw[hsq_rpow]at hmul';linarith only[hmul']
    exact hlog2N.trans hmul
  have hrb_pos:(0:ℝ)<(qbfBinBound N:ℝ) :=
    Nat.cast_pos.mpr (Odd.pos (aV N (by omega) ⟨m+1,by omega⟩).1)
  have h2N_pos:(0:ℝ)<((2*N-1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
  have hprod_le:(((2*N-1)*qbfBinBound N:ℕ):ℝ)≤C^N:=by
    rw[←Real.exp_log (show(0:ℝ)<(((2*N-1)*qbfBinBound N:ℕ):ℝ)from by
        rw[Nat.cast_mul];exact mul_pos h2N_pos hrb_pos),
      ←Real.exp_log (pow_pos (by linarith only[hC]:(0:ℝ)<C) N)]
    refine Real.exp_le_exp.mpr ?_
    rw[Nat.cast_mul,Real.log_mul (ne_of_gt h2N_pos) (ne_of_gt hrb_pos),Real.log_pow]
    linarith only[h1,h2]
  have hsimp_le:minOddURSSimp N≤(2*N-1)*qbfBinBound N:=by
    rcases hpart1 N (by omega) ⟨m+1,by omega⟩with⟨_,_,_,a,b,_,_⟩
    exact a.trans b
  exact le_trans (Nat.cast_le.mpr hsimp_le) hprod_le
/-! ### Pillar IV: Group-Induced Classification, Exact Rigidity, and Parity Dichotomy -/
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem cW {n : ℕ} (hn : 1 ≤ n) {A : Fin (1 * n) → Fin n → Fin n} (hA : IsURS n 1 A) :
  ∃ C : Fin n → Fin n → Fin n, IsReducedUnitURS n C := by
 let z:Fin n:=⟨0,hn⟩;let r0:Fin n→Fin (1*n):=fun i=>⟨i.1,by omega⟩
 let A0:Fin n→Fin n→Fin n:=fun i j=>A (r0 i) j
 have Y:∀j p:Fin n,(univ.filter (fun i:Fin n=>A0 i j=p)).card=1:=fun j p=>by
  rw[←hA.2.1 j p]
  exact card_bij (fun i _ => r0 i) (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
   (fun _ _ _ _ e=>Fin.ext (by simpa only[r0] using congrArg Fin.val e))
   (fun i hi=>⟨⟨i.1,by omega⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)
 have Z:∀j1 j2 p q:Fin n,bivariateFreq A0 j1 j2 p q=bivariateFreq A j1 j2 p q :=
  fun j1 j2 p q=>card_bij (fun i _ => r0 i)
   (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
   (fun _ _ _ _ e=>Fin.ext (by simpa only[r0] using congrArg Fin.val e))
   (fun i hi=>⟨⟨i.1,by omega⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)
 let o:Perm (Fin n):=ofBijective (A0 z) (hA.1 (r0 z))
 let B:Fin n→Fin n→Fin n:=fun i j=>o.symm (A0 i j)
 have hBcol:∀j p:Fin n,(univ.filter (fun i:Fin n=>B i j=p)).card=1:=fun j p=>by
  have he:∀i,B i j=p↔A0 i j=o p:=fun _ => symm_apply_eq o
  simp only[he,Y]
 have hcol_bij:Bijective (fun i:Fin n=>B i z):=by
  refine(Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun p => ?_,rfl⟩
  obtain⟨i,hi⟩:=card_pos.mp (by rw[hBcol z p];omega)
  exact⟨i,(mem_filter.mp hi).2⟩
 let l:Perm (Fin n):=ofBijective (fun i=>B i z) hcol_bij;have h7:l z=z:=o.symm_apply_apply z
 let C:Fin n→Fin n→Fin n:=fun i j=>B (l.symm i) j
 have hCb:∀j1 j2 p q:Fin n,
   bivariateFreq C j1 j2 p q=bivariateFreq A j1 j2 (o p) (o q):=fun j1 j2 p q=>by
  rw[←Z]
  exact card_bij (fun i _ => l.symm i) (fun i hi=>by
    rcases(mem_filter.mp hi).2 with⟨e1,e2⟩
    exact mem_filter.mpr ⟨mem_univ _,(symm_apply_eq o).mp e1,(symm_apply_eq o).mp e2⟩)
   (fun _ _ _ _ e=>l.symm.injective e)
   (fun i hi=>⟨l i,mem_filter.mpr ⟨mem_univ _,by
    rcases(mem_filter.mp hi).2 with⟨e1,e2⟩
    dsimp only[C,B];rw[l.symm_apply_apply]
    exact⟨(symm_apply_eq o).mpr e1,(symm_apply_eq o).mpr e2⟩⟩,
    l.symm_apply_apply i⟩)
 refine⟨C,fun i=>o.symm.bijective.comp (hA.1 (r0 (l.symm i))),fun j p=>by
   rw[←hBcol j p]
   exact card_bij (fun i _ => l.symm i) (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ e=>l.symm.injective e)
    (fun i hi=>⟨l i,mem_filter.mpr ⟨mem_univ _,by
     dsimp only[C];rw[l.symm_apply_apply];exact(mem_filter.mp hi).2⟩,
     l.symm_apply_apply i⟩),
  fun j1 j2 d9 p q=>by rw[hCb,hCb];exact hA.2.2 j1 j2 d9 (o p) (o q),
  fun i j hi=>by
   have hiz:i=z:=Fin.ext hi;rw[hiz];dsimp only[C,B]
   rw[show l.symm z=z from l.injective (by rw[l.apply_symm_apply,h7])]
   exact o.symm_apply_apply j,
  fun i j hj=>by
   have hjz:j=z:=Fin.ext hj
   rw[hjz];exact l.apply_symm_apply i⟩
private theorem a8 {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → Fin n} (hA : IsReducedUnitURS n A) :
  let z : Fin n := ⟨0, hn⟩
  (∀ a, A z a = a) ∧ (∀ a, A a z = a) ∧ (∀ a, A a a = z) ∧
  (∀ a b, A a b = A b a) ∧ (∀ a b, A (A a b) b = a) ∧
  (∀ a b c, A (A a b) c = A a (A b c)) := by
 intro z
 rcases hA with⟨_,d9,Z,e6,e8⟩
 have hzr:∀a,A z a=a:=fun a=>e6 z a rfl
 have hzc:∀a,A a z=a:=fun a=>e8 a z rfl
 have hcol_inj:∀j l o,A l j=A o j→l=o:=fun j l o he=>by
  rcases card_eq_one.mp (d9 j (A l j))with⟨w,hw⟩
  have m1:l∈({w}:Finset (Fin n)):=hw▸mem_filter.mpr ⟨mem_univ _,rfl⟩
  have m2:o∈({w}:Finset (Fin n)):=hw▸mem_filter.mpr ⟨mem_univ _,he.symm⟩
  exact(mem_singleton.mp m1).trans (mem_singleton.mp m2).symm
 have hex_swap:∀j1 j2:Fin n,j1≠j2→∀i:Fin n,
   ∃i' : Fin n,A i' j1=A i j2∧A i' j2=A i j1:=fun j1 j2 e7 i=>by
  have hpos:0<bivariateFreq A j1 j2 (A i j1) (A i j2) :=
   card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl,rfl⟩⟩
  rw[Z j1 j2 e7]at hpos
  rcases card_pos.mp hpos with⟨i',Y⟩
  exact⟨i',(mem_filter.mp Y).2⟩
 have hrinv:∀a b,A (A a b) b=a:=fun a b=>by
  by_cases hb:b=z
  · rw[hb,hzc,hzc]
  · rcases hex_swap z b (Ne.symm hb) a with⟨i',h1,h2⟩
    rw[hzc]at h1 h2;rwa[←h1]
 have hdiag:∀a,A a a=z:=fun a=>by have:=hrinv z a;rwa[hzr]at this
 have hcomm:∀a b,A a b=A b a:=fun a b=>by
  by_cases hab:a=b
  · rw[hab]
  · rcases hex_swap a b hab b with⟨i',h1,h2⟩
    rw[hdiag]at h1;have Y:i'=a:=hcol_inj a i' a (h1.trans (hdiag a).symm);rw[←h2,Y]
 have hassoc:∀a b c,A (A a b) c=A a (A b c):=fun a b c=>by
  by_cases hac:a=c
  · rw[hac,hcomm c b,hrinv,hcomm c (A b c),hrinv]
  · rcases hex_swap a c hac b with⟨i',h1,h2⟩
    have e1:i'=A a (A b c):=by rw[←h1,hcomm a (A i' a),hrinv]
    have e2:i'=A (A a b) c:=by rw[hcomm a b,←h2,hrinv]
    exact e2.symm.trans e1
 exact⟨hzr,hzc,hdiag,hcomm,hrinv,hassoc⟩
private theorem bC (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private theorem ck (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x<;>[left;right]<;>rfl
private theorem cO {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → Fin n} (hA : IsReducedUnitURS n A) :
  ∃ inst : AddCommGroup (Fin n),@Zero.zero (Fin n) inst.toZero = ⟨0, hn⟩ ∧
   (∀ a b : Fin n, @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst.toAdd) a b = A a b) ∧
   (∀ a : Fin n, @HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst.toAdd) a a =
    @Zero.zero (Fin n) inst.toZero) :=
 let L := a8 hn hA;let z0 : Fin n := ⟨0, hn⟩
 let ns : ℕ → Fin n → Fin n := fun k a => Nat.rec z0 (fun _ r => A r a) k
 ⟨{ add := A, add_assoc := L.2.2.2.2.2, zero := z0, zero_add := L.1, add_zero := L.2.1,
    neg := id, sub := A, sub_eq_add_neg := fun _ _ => rfl,
    neg_add_cancel := L.2.2.1, add_comm := L.2.2.2.1,
    nsmul := ns, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
    zsmul := fun z a => match z with
      | Int.ofNat k => ns k a | Int.negSucc k => ns (k + 1) a,
    zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl,
    zsmul_neg' := fun _ _ => rfl }, rfl, fun _ _ => rfl, L.2.2.1⟩
private theorem cl {α : Type*} (l o : AddCommGroup α)
  (Y : ∀ a b : α, @HAdd.hAdd α α α (@instHAdd α l.toAdd) a b =
   @HAdd.hAdd α α α (@instHAdd α o.toAdd) a b) : l = o := by
 have haf:l.add=o.add:=funext fun a=>funext fun b=>Y a b
 have hz:l.zero=o.zero:=by
  have h1:l.add o.zero l.zero=o.zero:=l.add_zero o.zero
  have h2:o.add o.zero l.zero=l.zero:=o.zero_add l.zero;rw[haf]at h1;exact h2.symm.trans h1
 have hng:l.neg=o.neg:=funext fun a=>by
  have h1:o.add (l.neg a) a=o.zero:=by rw[←haf,←hz];exact l.neg_add_cancel a
  let _ : AddCommGroup α := o;exact add_right_cancel (h1.trans (neg_add_cancel a).symm)
 have hsb:l.sub=o.sub:=funext fun a=>funext fun b=>(l.sub_eq_add_neg a b).trans (by
  change l.add a (l.neg b) = _;rw[haf,hng];exact(o.sub_eq_add_neg a b).symm)
 have hns:l.nsmul=o.nsmul:=funext fun k=>funext fun a=>by
  induction k with
  | zero=>exact(l.nsmul_zero a).trans (hz.trans (o.nsmul_zero a).symm)
  | succ k ih =>
   exact(l.nsmul_succ k a).trans (by
    change l.add (l.nsmul k a) a = _;rw[haf,ih];exact(o.nsmul_succ k a).symm)
 have hz_nat:∀k a,l.zsmul (Int.ofNat k) a=o.zsmul (Int.ofNat k) a:=fun k a=>by
  induction k with
  | zero=>exact(l.zsmul_zero' a).trans (hz.trans (o.zsmul_zero' a).symm)
  | succ k ih =>
   exact(l.zsmul_succ' k a).trans (by
    change l.add (l.zsmul (Int.ofNat k) a) a = _
    rw[haf,ih];exact(o.zsmul_succ' k a).symm)
 have hzs:l.zsmul=o.zsmul:=funext fun z=>funext fun a=>by
  cases z with
  | ofNat k=>exact hz_nat k a
  | negSucc k =>
   exact(l.zsmul_neg' k a).trans (by
    change l.neg (l.zsmul (Int.ofNat k.succ) a) = _
    rw[hng,hz_nat k.succ a];exact(o.zsmul_neg' k a).symm)
 have has:l.toAddSemigroup=o.toAddSemigroup:=by
  have : (@AddSemigroup.mk α ⟨l.add⟩ l.add_assoc) =
   (@AddSemigroup.mk α ⟨o.add⟩ o.add_assoc):=by congr 1;exact congrArg Add.mk haf
  exact this
 have hz0:l.toZero=o.toZero:=congrArg Zero.mk hz;have hng0:l.toNeg=o.toNeg:=congrArg Neg.mk hng
 have hsb0:l.toSub=o.toSub:=congrArg Sub.mk hsb
 have ham:l.toAddMonoid=o.toAddMonoid :=
  (fun(s1 s2:AddSemigroup α) (z1 z2:Zero α) (n1 n2:ℕ → α → α) (es:s1=s2) (ez:z1=z2) (en:n1=n2)
    (p1:∀a,@Add.add α s1.toAdd z1.zero a=a)
    (q1:∀a,@Add.add α s1.toAdd a z1.zero=a)
    (r1:∀a,n1 0 a=z1.zero)
    (t1:∀(n:ℕ) a,n1 n.succ a = @Add.add α s1.toAdd (n1 n a) a)
    (p2:∀a,@Add.add α s2.toAdd z2.zero a=a)
    (q2:∀a,@Add.add α s2.toAdd a z2.zero=a)
    (r2:∀a,n2 0 a=z2.zero)
    (t2:∀(n:ℕ) a,n2 n.succ a = @Add.add α s2.toAdd (n2 n a) a) =>
   show id (α:=AddMonoid α) { toAddSemigroup:=s1,zero:=z1.zero,zero_add:=p1,
                              add_zero:=q1,nsmul:=n1,nsmul_zero:=r1,nsmul_succ:=t1 } =
     { toAddSemigroup:=s2,zero:=z2.zero,zero_add:=p2,add_zero:=q2,
       nsmul:=n2,nsmul_zero:=r2,nsmul_succ:=t2 } from by
     subst es ez en;rfl)
   l.toAddSemigroup o.toAddSemigroup l.toZero o.toZero l.nsmul o.nsmul has hz0 hns
   l.zero_add l.add_zero l.nsmul_zero l.nsmul_succ
   o.zero_add o.add_zero o.nsmul_zero o.nsmul_succ
 have hsn:l.toSubNegMonoid=o.toSubNegMonoid :=
  (fun(m1 m2:AddMonoid α) (ng1 ng2:Neg α) (sb1 sb2:Sub α) (zs1 zs2:ℤ → α → α)
    (em:m1=m2) (eng:ng1=ng2) (esb:sb1=sb2) (ezs:zs1=zs2)
    (p1:∀a b,sb1.sub a b = @Add.add α m1.toAdd a (ng1.neg b))
    (q1:∀a,zs1 0 a = @Zero.zero α m1.toZero)
    (r1:∀(n:ℕ) a,zs1 (Int.ofNat n.succ) a = @Add.add α m1.toAdd (zs1 (Int.ofNat n) a) a)
    (t1:∀(n:ℕ) a,zs1 (Int.negSucc n) a=ng1.neg (zs1 (Int.ofNat n.succ) a))
    (p2:∀a b,sb2.sub a b = @Add.add α m2.toAdd a (ng2.neg b))
    (q2:∀a,zs2 0 a = @Zero.zero α m2.toZero)
    (r2:∀(n:ℕ) a,zs2 (Int.ofNat n.succ) a = @Add.add α m2.toAdd (zs2 (Int.ofNat n) a) a)
    (t2:∀(n:ℕ) a,zs2 (Int.negSucc n) a=ng2.neg (zs2 (Int.ofNat n.succ) a)) =>
   show id (α:=SubNegMonoid α) { toAddMonoid:=m1,neg:=ng1.neg,sub:=sb1.sub,sub_eq_add_neg:=p1,
                                 zsmul:=zs1,zsmul_zero':=q1,zsmul_succ':=r1,zsmul_neg':=t1 } =
     { toAddMonoid:=m2,neg:=ng2.neg,sub:=sb2.sub,sub_eq_add_neg:=p2,
       zsmul:=zs2,zsmul_zero':=q2,zsmul_succ':=r2,zsmul_neg':=t2 } from by
     subst em eng esb ezs;rfl)
   l.toAddMonoid o.toAddMonoid l.toNeg o.toNeg l.toSub o.toSub l.zsmul o.zsmul
   ham hng0 hsb0 hzs l.sub_eq_add_neg l.zsmul_zero' l.zsmul_succ' l.zsmul_neg'
   o.sub_eq_add_neg o.zsmul_zero' o.zsmul_succ' o.zsmul_neg'
 have hag:l.toAddGroup=o.toAddGroup:=by
  change(@AddGroup.mk α l.toSubNegMonoid l.neg_add_cancel) =
   (@AddGroup.mk α o.toSubNegMonoid o.neg_add_cancel)
  generalize l.neg_add_cancel=p1,o.neg_add_cancel=p2
  revert p1 p2;rw[hsn];intro _ _;rfl
 change(@AddCommGroup.mk α l.toAddGroup l.add_comm)=(@AddCommGroup.mk α o.toAddGroup o.add_comm)
 generalize l.add_comm=c1,o.add_comm=c2
 revert c1 c2;rw[hag];intro _ _;rfl
private theorem db {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → Fin n} (hA : IsReducedUnitURS n A) :
  ∃ s : ℕ, n = 2 ^ s := by
 rcases a8 hn hA with⟨e8,e7,e6,o,Y,l⟩
 let z:Fin n:=⟨0,hn⟩
 have hgrow:∀k:ℕ,k≤n→∃(s : ℕ) (S:Finset (Fin n)),S.card=2^s∧z∈S ∧ (∀x∈S,∀y∈S,A x y∈S)∧k≤S.card:=by
  intro k
  induction k with
  | zero =>
   exact fun _ => ⟨0,{z},card_singleton z,mem_singleton_self z,fun x hx y hy=>by
    rw[mem_singleton.mp hx,mem_singleton.mp hy,e7]
    exact mem_singleton_self z,by omega⟩
  | succ k ih =>
   intro hk
   rcases ih (by omega)with⟨s,S,d9,h0,Z,_⟩
   by_cases hgt:k+1≤S.card
   · exact⟨s,S,d9,h0,Z,hgt⟩
   · obtain⟨v,_,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card
       (by rw[card_fin];omega:S.card<(univ:Finset (Fin n)).card)
     have hvi:Injective (A v):=fun x y e=>by rw[←Y x v,o x v,e,o v y,Y]
     let vS:Finset (Fin n):=S.map ⟨A v,hvi⟩
     have hd:Disjoint S vS:=disjoint_left.mpr fun y hy e9=>by
      rcases Finset.mem_map.mp e9 with⟨x,hx,he⟩
      have hve:v=A y x:=by change A v x=y at he;rw[←he,Y]
      exact hv (hve▸Z y hy x hx)
     have hcard:(S∪vS).card=2^(s+1):=by rw[card_union_of_disjoint hd,card_map,d9,pow_succ];ring
     refine⟨s+1,S∪vS,hcard,Finset.mem_union_left _ h0,fun a ha b hb => ?_,by
      rw[hcard,pow_succ];have:=Nat.one_le_two_pow (n:=s);omega⟩
     rcases mem_union.mp ha with haS|hav <;>
      rcases mem_union.mp hb with hbS|hbv
     · exact Finset.mem_union_left _ (Z a haS b hbS)
     · rcases Finset.mem_map.mp hbv with⟨y,hy,rfl⟩
       exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨A a y,Z a haS y hy,by
        change A v (A a y)=A a (A v y);rw[←l,o v a,l]⟩)
     · rcases Finset.mem_map.mp hav with⟨x,hx,rfl⟩
       exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨A x b,Z x hx b hbS,(l v x b).symm⟩)
     · rcases Finset.mem_map.mp hav with⟨x,hx,rfl⟩
       rcases Finset.mem_map.mp hbv with⟨y,hy,rfl⟩
       have he:A (A v x) (A v y)=A x y:=by rw[←l,o (A v x) v,←l,e6,e8]
       change A (A v x) (A v y)∈_;rw[he];exact Finset.mem_union_left _ (Z x hx y hy)
 have _ := e7
 rcases hgrow n le_rfl with⟨s,S,d9,_,_,ee⟩
 have hle2:S.card≤n:=(card_le_univ S).trans (le_of_eq (Fintype.card_fin n))
 exact⟨s,by omega⟩
private theorem dW {s : ℕ} {A : Fin (2 ^ s) → Fin (2 ^ s) → Fin (2 ^ s)}
  (hA : IsReducedUnitURS (2 ^ s) A) :
  ∃ f : (Fin s → ZMod 2) ≃ Fin (2 ^ s),
   f 0 = ⟨0, Nat.two_pow_pos s⟩ ∧ ∀ u v, f (u + v) = A (f u) (f v) := by
 rcases a8 Nat.one_le_two_pow hA with
  ⟨e7,Y,Z,e6,d9,l⟩
 let z:Fin (2^s):=⟨0,Nat.two_pow_pos s⟩
 let linC:(k:ℕ)→(Fin k→Fin (2^s))→(Fin k→ZMod 2)→Fin (2^s):=fun k =>
  Nat.rec (motive:=fun k=>(Fin k→Fin (2^s))→(Fin k→ZMod 2)→Fin (2^s))
   (fun _ _ => z)
   (fun k rec b v=>A (rec (fun i=>b i.castSucc) (fun i=>v i.castSucc))
    (if v (Fin.last k)=0 then z else b (Fin.last k))) k
 have hzero:∀k b,linC k b 0=z:=fun k=>by
  induction k with
  | zero=>exact fun _ => rfl
  | succ k ih =>
   intro b;dsimp only[linC];rw[show(fun i:Fin k=>(0:Fin (k+1)→ZMod 2) i.castSucc)=0 from rfl]
   exact(congrArg₂ A (ih _) (if_pos rfl)).trans (Y z)
 have hadd_c:∀k (b:Fin k→Fin (2^s)) u v,linC k b (u+v)=A (linC k b u) (linC k b v):=fun k=>by
  induction k with
  | zero=>exact fun _ _ _ => (Y z).symm
  | succ k ih =>
   intro b u v
   have hmid:∀p q r t:Fin (2^s),A (A p q) (A r t)=A (A p r) (A q t) :=
    fun p q r t=>by rw[l,←l q r t,e6 q r,l r q t,←l]
   have hbit:(if u (Fin.last k)+v (Fin.last k)=0 then z else b (Fin.last k)) =
     A (if u (Fin.last k)=0 then z else b (Fin.last k))
      (if v (Fin.last k)=0 then z else b (Fin.last k)):=by
    rcases ck (u (Fin.last k))with e1|e1 <;>
     rcases ck (v (Fin.last k))with e2|e2<;>rw[e1,e2]
    · exact(Y z).symm
    · exact(e7 _).symm
    · exact(Y _).symm
    · exact(Z _).symm
   dsimp only[linC]
   exact(congrArg₂ A (ih (fun i=>b i.castSucc) (fun i=>u i.castSucc)
    (fun i=>v i.castSucc)) hbit).trans (hmid _ _ _ _)
 have hstep:∀k:ℕ,k≤s→∃b : Fin k→Fin (2^s),Injective (linC k b):=by
  intro k;induction k with
  | zero=>exact fun _ => ⟨fun i=>i.elim0,fun _ _ _ => funext fun i=>i.elim0⟩
  | succ k ih =>
   intro hk;rcases ih (by omega)with⟨b,o⟩;let S:Finset (Fin (2^s)):=univ.map ⟨linC k b,o⟩
   obtain⟨w,_,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card (by
    rw[card_map,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,card_fin]
    exact Nat.pow_lt_pow_right (by omega) (by omega):S.card<(univ:Finset (Fin (2^s))).card)
   refine⟨Fin.snoc b w,fun u v he => ?_⟩
   have h0:linC (k+1) (Fin.snoc b w) (u+v)=z:=by rw[hadd_c (k+1),he,Z]
   dsimp only[linC]at h0;simp only[Fin.snoc_castSucc,Fin.snoc_last]at h0
   have hlast:(u+v) (Fin.last k)=0:=by
    by_contra hne;rw[if_neg hne]at h0
    have hwe:linC k b (fun i=>(u+v) i.castSucc)=w:=by rw[←d9 (linC k b _) w,h0,e7]
    exact hw (Finset.mem_map.mpr ⟨_,mem_univ _,hwe⟩)
   rw[if_pos hlast,Y]at h0;have hpre:=o (h0.trans (hzero k b).symm)
   funext i
   have hi:u i+v i=0:=Fin.lastCases hlast (fun j=>congrFun hpre j) i
   rcases ck (u i)with e1|e1<;>rcases ck (v i)with e2|e2 <;>
    rw[e1,e2]at hi ⊢<;>first|rfl|exact absurd hi one_ne_zero
 rcases hstep s le_rfl with⟨b,o⟩
 exact⟨ofBijective (linC s b) ((Fintype.bijective_iff_injective_and_card _).mpr
  ⟨o,by simp only[Fintype.card_fun,ZMod.card,Fintype.card_fin]⟩),
  hzero s b,hadd_c s b⟩
private theorem d5 (s : ℕ) : (univ.filter (fun g : Perm (Fin s → ZMod 2) =>
      g 0 = 0 ∧ ∀ u v, g (u + v) = g u + g v)).card =
    ∏ i : Fin s, (2 ^ s - 2 ^ i.1) := by
  classical
  let V:=Fin s→ZMod 2;have htwo:∀v:V,v+v=0:=fun v=>funext fun i=>bC (v i)
  let linC:∀k:ℕ,(Fin k→V)→(Fin k→ZMod 2)→V:=fun _ b v=>∑i,if v i=0 then 0 else b i
  have hadd_c:∀k (b:Fin k→V) u v,linC k b (u+v)=linC k b u+linC k b v:=fun k b u v=>by
      dsimp only[linC];rw[←sum_add_distrib];refine sum_congr rfl fun i _ => ?_
      change(if u i+v i=0 then 0 else b i) = _
      have hc:∀x:ZMod 2,x=0∨x=1:=fun x=>by fin_cases x<;>[left;right]<;>rfl
      rcases hc (u i)with e1|e1<;>rcases hc (v i)with e2|e2 <;>
        rw[e1,e2]<;>simp only[add_zero,zero_add,one_ne_zero,↓reduceIte,
          show(1:ZMod 2)+1=0 from rfl,htwo]
  have hbasis_card:∀k:ℕ,k≤s→(univ.filter (fun b:Fin k→V=>Injective (linC k b))).card =
      ∏i:Fin k,(2^s-2^i.1):=by
    intro k
    induction k with
    | zero =>
      intro _
      have hall:univ.filter (fun b:Fin 0→V=>Injective (linC 0 b)) =
          univ :=
        filter_true_of_mem fun _ _ u v _ => funext fun i=>i.elim0
      rw[hall,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero]
      exact Finset.univ_eq_empty_iff.mpr Fin.isEmpty▸rfl
    | succ k ih =>
      intro hk;let Bk:=univ.filter (fun b:Fin k→V=>Injective (linC k b))
      let Bk1:=univ.filter (fun b:Fin (k+1)→V=>Injective (linC (k+1) b))
      have hsnoc_iff:∀(b:Fin k→V) (w:V),Injective (linC (k+1) (Fin.snoc b w)) ↔
            (Injective (linC k b)∧w ∉ univ.image (linC k b)):=by
        intro b w
        have hsn:∀v:Fin (k+1)→ZMod 2,linC (k+1) (Fin.snoc b w) v=linC k b (fun i=>v i.castSucc) +
              (if v (Fin.last k)=0 then 0 else w):=fun v=>by
          dsimp only[linC];rw[Fin.sum_univ_castSucc];simp only[Fin.snoc_castSucc,Fin.snoc_last]
        constructor
        · intro d9
          refine⟨fun q5 q6 he=>funext fun i => ?_,fun e8 => ?_⟩
          · have:=congrFun (d9 (a₁ := Fin.snoc q5 0) (a₂ := Fin.snoc q6 0) (by
              simp only[hsn,Fin.snoc_castSucc,Fin.snoc_last,↓reduceIte,add_zero,he]))
              i.castSucc
            simpa only[Fin.snoc_castSucc] using this
          · rcases mem_image.mp e8 with⟨u,_,hu⟩
            have:=congrFun (d9 (a₁ := Fin.snoc u 0) (a₂ := Fin.snoc 0 1) (by
              simp only[hsn,Fin.snoc_castSucc,Fin.snoc_last,↓reduceIte,add_zero,one_ne_zero,hu]
              have h0:linC k b 0=0:=by
                dsimp only[linC];simp only[Pi.zero_apply,↓reduceIte,sum_const_zero]
              change w=linC k b 0+w;rw[h0,zero_add])) (Fin.last k)
            simp only[Fin.snoc_last]at this;exact zero_ne_one this
        · rintro⟨d9,hnot⟩ q5 q6 he
          have h0:linC (k+1) (Fin.snoc b w) (q5+q6)=0:=by rw[hadd_c,he,htwo]
          rw[hsn]at h0
          have hl:(q5+q6) (Fin.last k)=0:=by
            by_contra hne;rw[if_neg hne]at h0
            refine hnot (mem_image.mpr ⟨fun i=>(q5+q6) i.castSucc,mem_univ _,?_⟩)
            calc linC k b (fun i=>(q5+q6) i.castSucc)
                = (linC k b (fun i=>(q5+q6) i.castSucc)+w)+w:=by rw[add_assoc,htwo,add_zero]
              _ = w:=by rw[h0,zero_add]
          rw[if_pos hl,add_zero]at h0
          have hz:linC k b 0=0:=by
            dsimp only[linC];simp only[Pi.zero_apply,↓reduceIte,sum_const_zero]
          have hp:=d9 (h0.trans hz.symm)
          have hsum0:q5+q6=0:=funext fun i=>Fin.lastCases hl (fun j=>congrFun hp j) i
          funext i
          have hi:q5 i+q6 i=0:=congrFun hsum0 i
          have hc:∀x:ZMod 2,x=0∨x=1:=fun x=>by fin_cases x<;>[left;right]<;>rfl
          rcases hc (q5 i)with e1|e1<;>rcases hc (q6 i)with e2|e2 <;>
            rw[e1,e2]at hi ⊢<;>first|rfl|exact absurd hi one_ne_zero
      let S:=Bk.sigma (fun b=>univ\univ.image (linC k b))
      have hbij:Bk1.card=S.card:=card_bij (fun b _ => ⟨fun i=>b i.castSucc,b (Fin.last k)⟩)
        (fun b hb=>by
          have hsn:Fin.snoc (fun i:Fin k=>b i.castSucc) (b (Fin.last k))=b:=Fin.snoc_init_self b
          have h1:=(hsnoc_iff (fun i=>b i.castSucc) (b (Fin.last k))).mp
            (hsn.symm▸(mem_filter.mp hb).2)
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1.1⟩,
            Finset.mem_sdiff.mpr ⟨mem_univ _,h1.2⟩⟩)
        (fun l _ o _ he=>by
          rcases Sigma.mk.inj_iff.mp he with⟨e1,e2⟩
          rw[heq_eq_eq]at e2
          funext i;exact Fin.lastCases e2 (fun j=>congrFun e1 j) i)
        (fun⟨b,w⟩ hs=>by
          rcases mem_sigma.mp hs with⟨hb,hw⟩
          refine⟨Fin.snoc b w,mem_filter.mpr ⟨mem_univ _,
            (hsnoc_iff b w).mpr ⟨(mem_filter.mp hb).2,(Finset.mem_sdiff.mp hw).2⟩⟩,?_⟩
          simp only[Fin.snoc_castSucc,Fin.snoc_last])
      rw[hbij,card_sigma,sum_congr rfl (fun b hb=>by
        rw[card_sdiff_of_subset (subset_univ _),card_image_of_injective _ (mem_filter.mp hb).2,
          card_univ,card_univ,show Fintype.card V=2^s from by
            simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin],
          show Fintype.card (Fin k→ZMod 2)=2^k from by
            simp only[Fintype.card_fun,ZMod.card,Fintype.card_fin]]),
        sum_const,smul_eq_mul,ih (by omega),Fin.prod_univ_castSucc]
      simp only[Fin.val_castSucc,Fin.val_last]
  rw[←hbasis_card s le_rfl];let std:Fin s→V:=fun i j=>if j=i then 1 else 0
  have hlin_std:∀(g:V→V),(g 0=0)→(∀u v,g (u+v)=g u+g v) →
      ∀v:V,linC s (fun i=>g (std i)) v=g v:=fun g e6 e7 v=>by
    have hv:v=∑i:Fin s,if v i=0 then(0:V)else std i:=funext fun j=>by
      rw[Finset.sum_apply]
      have he:∀i:Fin s,(if v i=0 then(0:V)else std i) j =
          if i=j then v j else 0:=fun i=>by
        by_cases hij:i=j
        · subst hij;dsimp only[std]
          rcases ck (v i)with h0|h1
          · rw[h0,if_pos rfl,if_pos rfl];rfl
          · rw[h1,if_neg (one_ne_zero:(1:ZMod 2)≠0),if_pos rfl]
        · dsimp only[std]
          by_cases h0:v i=0
          · rw[if_pos h0,if_neg hij];rfl
          · rw[if_neg h0,if_neg (Ne.symm hij),if_neg hij]
      simp only[he,sum_ite_eq',mem_univ,↓reduceIte]
    have hsum:∀(I:Finset (Fin s)) (F:Fin s→V),g (∑i∈I,F i)=∑i∈I,g (F i):=by
      intro I F;induction I using Finset.induction_on with
      | empty=>simp only[Finset.sum_empty,e6]
      | @insert a J ha ih=>rw[sum_insert ha,e7,ih,sum_insert ha]
    conv_rhs=>rw[hv]
    rw[hsum];dsimp only[linC];refine sum_congr rfl fun i _ => ?_
    split_ifs<;>[exact e6.symm;rfl]
  refine card_bij (fun g _ i=>g (std i)) (fun g hg=>by
      rcases(mem_filter.mp hg).2 with⟨e6,e7⟩
      refine mem_filter.mpr ⟨mem_univ _,fun u v he => ?_⟩
      rw[hlin_std g e6 e7,hlin_std g e6 e7]at he;exact g.injective he)
    (fun Y q0 Z q4 he=>Equiv.ext fun v=>by
      rcases(mem_filter.mp q0).2 with⟨z1,a1⟩
      rcases(mem_filter.mp q4).2 with⟨z2,a2⟩
      rw[←hlin_std Y z1 a1,←hlin_std Z z2 a2,he])
    (fun b hb=>by
      have d9:=(mem_filter.mp hb).2
      have hbij:Bijective (linC s b):=(Fintype.bijective_iff_injective_and_card _).mpr ⟨d9,rfl⟩
      refine⟨ofBijective (linC s b) hbij,mem_filter.mpr ⟨mem_univ _,
        by change linC s b 0=0;dsimp only[linC]
           simp only[Pi.zero_apply,↓reduceIte,sum_const_zero],
        fun u v=>hadd_c s b u v⟩,funext fun i => ?_⟩
      change linC s b (std i)=b i;dsimp only[linC,std]
      have he:∀j:Fin s,(if(if j=i then(1:ZMod 2)else 0)=0 then 0 else b j) =
          if j=i then b i else 0:=fun j=>by
        by_cases h:j=i
        · subst h;simp only[↓reduceIte,one_ne_zero]
        · simp only[h,↓reduceIte]
      rw[sum_congr rfl (fun j _ => he j),sum_ite_eq',if_pos (mem_univ i)])
end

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
  have hex:∀n:ℕ,1≤n→((∃A,IsURS n 1 A)↔∃s : ℕ,n=2^s):=fun n hn =>
    ⟨fun⟨A,hA⟩ => let ⟨C,hC⟩:=cW hn hA;db hn hC,fun⟨s,hs⟩=>hs ▸ let ⟨A,hA⟩:=a4 s;⟨A,hA.1⟩⟩
  have hmin1:∀n:ℕ,2≤n→Even n→(minOddURS n=1↔∃s : ℕ,1≤s∧n=2^s):=by
    intro n hn he
    rcases aC hn he with⟨hpos,_,hA,_,hiff⟩
    constructor
    · intro h1
      rcases(hex n (by omega)).mp (h1▸hA)with⟨s,hs⟩
      refine⟨s,?_,hs⟩
      by_cases hs0:s=0
      · subst hs0;omega
      · omega
    · rintro⟨s,_,hs⟩
      have hle:=(hiff 1 odd_one).mp ((hex n (by omega)).mpr ⟨s,hs⟩);omega
  have h6:minOddURS 6=3:=by
    rcases aC (by omega:2≤6) ⟨3,rfl⟩with⟨hpos,hod,_,hle,_⟩
    have hb:qbfBinBound 6=3:=by rw[show(6:ℕ)=4*1+2 from rfl,aa le_rfl,af le_rfl]
    have hle3:minOddURS 6≤3:=hle.trans ((ag 6 (by omega) ⟨3,rfl⟩).2.1.trans (le_of_eq hb))
    have hne1:minOddURS 6≠1:=fun h1=>by
      rcases(hmin1 6 (by omega) ⟨3,rfl⟩).mp h1 with⟨s,_,hs⟩
      by_cases hs3:s<3
      · rcases(by omega:s=0∨s=1∨s=2)with rfl|rfl|rfl<;>omega
      · have h8:2^3≤2^s:=Nat.pow_le_pow_right (by omega) (by omega);norm_num at h8;omega
    rcases hod with⟨t,ht⟩;omega
  refine⟨fun n hn A hA =>
    let ⟨inst,hz,ha,h2⟩:=cO hn hA
    ⟨inst,hz,ha,h2,fun inst' h=>cl inst' inst fun a b =>
      (h a b).trans (ha a b).symm⟩,hex,hmin1,h6,fun s => ?_⟩
  classical
  let V:=Fin s→ZMod 2;let z:Fin (2^s):=⟨0,Nat.two_pow_pos s⟩
  have htwo:∀v:V,v+v=0:=fun v=>funext fun i=>bC (v i)
  let B:Finset (V≃Fin (2^s)):=Finset.univ.filter (fun f=>f 0=z)
  have hBc:B.card=(2^s-1).factorial:=by
    obtain⟨e₀⟩:Nonempty (V≃Fin (2^s)):=⟨Fintype.equivOfCardEq (by
      simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin])⟩
    let f₀ : V≃Fin (2^s):=e₀.trans (Equiv.swap (e₀ 0) z)
    have hf₀ : f₀ 0=z:=by simp only[f₀,Equiv.trans_apply,Equiv.swap_apply_left]
    let T:={x:Fin (2^s) // x≠z}
    have hTc:Fintype.card T=2^s-1:=by
      rw[Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
    have hperm:(Finset.univ:Finset (Equiv.Perm T)).card=(2^s-1).factorial:=by
      rw[Finset.card_univ,Fintype.card_perm,hTc]
    rw[←hperm]
    refine Finset.card_bij (fun f hf =>
      let hfz:f 0=z:=(Finset.mem_filter.mp hf).2;let p:Equiv.Perm (Fin (2^s)):=f₀.symm.trans f
      have hpz:p z=z:=by simp only[p,Equiv.trans_apply,←hf₀,f₀.symm_apply_apply,hfz]
      { toFun:=fun x=>⟨p x.1,fun e=>x.2 (p.injective (e.trans hpz.symm))⟩
        invFun:=fun x=>⟨p.symm x.1,fun e=>x.2 (by rw[←p.apply_symm_apply x.1,e,hpz])⟩
        left_inv:=fun x=>Subtype.ext (p.symm_apply_apply x.1)
        right_inv:=fun x=>Subtype.ext (p.apply_symm_apply x.1) })
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ h₁ f₂ h₂ he=>Equiv.ext fun v=>by
        by_cases hv:v=0
        · rw[hv,(Finset.mem_filter.mp h₁).2,(Finset.mem_filter.mp h₂).2]
        · have hne:f₀ v≠z:=fun e=>hv (f₀.injective (e.trans hf₀.symm))
          have hx:=congrArg (fun q:Equiv.Perm T=>(q ⟨f₀ v,hne⟩).1) he
          simpa only[Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.symm_apply_apply] using hx)
      (fun q _=>by
        let p:Equiv.Perm (Fin (2^s)) :=
          { toFun:=fun x=>if hx:x=z then z else(q ⟨x,hx⟩).1
            invFun:=fun x=>if hx:x=z then z else(q.symm ⟨x,hx⟩).1
            left_inv:=fun x=>by
              by_cases hx:x=z
              · simp only[hx,↓reduceDIte]
              · simp only[hx,(q ⟨x,hx⟩).2,↓reduceDIte,Subtype.coe_eta,Equiv.symm_apply_apply]
            right_inv:=fun x=>by
              by_cases hx:x=z
              · simp only[hx,↓reduceDIte]
              · simp only[hx,(q.symm ⟨x,hx⟩).2,↓reduceDIte,Subtype.coe_eta,Equiv.apply_symm_apply] }
        refine⟨f₀.trans p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simp only[p,Equiv.trans_apply,hf₀,↓reduceDIte,Equiv.coe_fn_mk]⟩,?_⟩
        refine Equiv.ext fun x=>Subtype.ext ?_
        change p (f₀ (f₀.symm x.1))=(q x).1
        rw[f₀.apply_symm_apply];exact dif_neg x.2)
  let phi:(V≃Fin (2^s))→(Fin (2^s)→Fin (2^s)→Fin (2^s)):=fun f i j=>f (f.symm i+f.symm j)
  have hphi_mem:∀f∈B,IsReducedUnitURS (2^s) (phi f):=fun f hf=>by
    have hfz:f.symm z=0:=f.injective (by rw[f.apply_symm_apply,(Finset.mem_filter.mp hf).2])
    refine⟨fun i=>f.bijective.comp ((Equiv.addLeft (f.symm i)).bijective.comp f.symm.bijective),
      fun j p => ?_,fun j₁ j₂ _ p q => ?_,fun i j hi => ?_,fun i j hj => ?_⟩
    · rw[Finset.card_eq_one];refine⟨f (f.symm p+f.symm j),?_⟩
      ext i;simp only[phi,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact⟨fun e=>f.symm.injective (by
          have he:f.symm i+f.symm j=f.symm p:=f.injective (e.trans (f.apply_symm_apply p).symm)
          rw[f.symm_apply_apply,←he,add_assoc,htwo,add_zero]),
        fun e=>by rw[e,f.symm_apply_apply,add_assoc,htwo,add_zero,f.apply_symm_apply]⟩
    · have hstep:∀u v:Fin (2^s),∀i:Fin (2^s),phi f i j₁ = u→phi f i j₂ = v →
          phi f (f (f.symm i+(f.symm u+f.symm v))) j₁ = v ∧
          phi f (f (f.symm i+(f.symm u+f.symm v))) j₂ = u:=fun u v i e1 e2=>by
        have a1:f.symm i+f.symm j₁ = f.symm u:=f.injective (e1.trans (f.apply_symm_apply u).symm)
        have a2:f.symm i+f.symm j₂ = f.symm v:=f.injective (e2.trans (f.apply_symm_apply v).symm)
        refine⟨?_,?_⟩
        · dsimp only[phi];rw[f.symm_apply_apply]
          refine(congrArg f ?_).trans (f.apply_symm_apply v)
          calc f.symm i+(f.symm u+f.symm v)+f.symm j₁
              = (f.symm i+f.symm j₁)+f.symm u+f.symm v:=by abel
            _ = f.symm v:=by rw[a1,htwo,zero_add]
        · dsimp only[phi];rw[f.symm_apply_apply]
          refine(congrArg f ?_).trans (f.apply_symm_apply u)
          calc f.symm i+(f.symm u+f.symm v)+f.symm j₂
              = (f.symm i+f.symm j₂)+f.symm v+f.symm u:=by abel
            _ = f.symm u:=by rw[a2,htwo,zero_add]
      exact Finset.card_bij (fun i _ => f (f.symm i+(f.symm p+f.symm q)))
        (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hstep p q i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2⟩)
        (fun _ _ _ _ e=>f.symm.injective (add_right_cancel (f.injective e)))
        (fun i hi=>⟨f (f.symm i+(f.symm p+f.symm q)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
            rw[add_comm (f.symm p) (f.symm q)]
            exact hstep q p i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2⟩,
          by rw[f.symm_apply_apply,add_assoc,htwo,add_zero,f.apply_symm_apply]⟩)
    · rw[show i=z from Fin.ext hi];dsimp only[phi];rw[hfz,zero_add,f.apply_symm_apply]
    · rw[show j=z from Fin.ext hj];dsimp only[phi];rw[hfz,add_zero,f.apply_symm_apply]
  let Red:=Finset.univ.filter (IsReducedUnitURS (2^s))
  let GL:=Finset.univ.filter (fun g:Equiv.Perm V=>g 0=0∧∀u v,g (u+v)=g u+g v)
  have hfib:∀A∈Red,(B.filter (fun f=>phi f=A)).card=∏i:Fin s,(2^s-2^i.1):=by
    intro A hA
    rcases dW (Finset.mem_filter.mp hA).2 with⟨f₀,hf₀z,hf₀a⟩
    rw[←d5 s]
    refine Finset.card_bij (fun f _ => f.trans f₀.symm) (fun f hf=>by
        rcases Finset.mem_filter.mp hf with⟨hfB,hfA⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,fun u v => ?_⟩
        · simp only[Equiv.trans_apply,(Finset.mem_filter.mp hfB).2]
          exact f₀.injective (by rw[f₀.apply_symm_apply,hf₀z])
        · apply f₀.injective
          simp only[Equiv.trans_apply,hf₀a,f₀.apply_symm_apply]
          rw[←hfA];dsimp only[phi];simp only[f.symm_apply_apply])
      (fun f₁ _ f₂ _ e=>Equiv.ext fun v=>f₀.symm.injective (congrArg (fun g:Equiv.Perm V=>g v) e))
      (fun g hg=>by
        rcases(Finset.mem_filter.mp hg).2 with⟨hg0,hga⟩
        have hgs:∀u v,g.symm (u+v)=g.symm u+g.symm v:=fun u v =>
          g.injective (by simp only[hga,g.apply_symm_apply])
        refine⟨g.trans f₀,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw[Equiv.trans_apply,hg0,hf₀z]⟩,funext fun i=>funext fun j => ?_⟩,
          by ext v;simp only[Equiv.trans_apply,f₀.symm_apply_apply]⟩
        dsimp only[phi];simp only[Equiv.symm_trans_apply,Equiv.trans_apply]
        rw[←hgs,g.apply_symm_apply,hf₀a,f₀.apply_symm_apply,f₀.apply_symm_apply])
  have hpart:B=Red.biUnion (fun A=>B.filter (fun f=>phi f=A)):=by
    ext f;simp only[Red,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨fun hf=>⟨phi f,hphi_mem f hf,hf,rfl⟩,fun⟨_,_,hf,_⟩=>hf⟩
  have _ := GL
  rw[←hBc,hpart,Finset.card_biUnion (fun A₁ _ A₂ _ h=>Finset.disjoint_left.mpr
    fun f h₁ h₂ => h ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)),
    Finset.sum_congr rfl hfib,Finset.sum_const,smul_eq_mul]
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem c4 {α : Type*} [Fintype α] [DecidableEq α]
  (k : ℕ) (S : Finset α) (o : Perm α) (ee : S.card = 2 * k)
  (l : ∀ x ∈ S, o x ∈ S ∧ o x ≠ x ∧ o (o x) = x) (e6 : ∀ x ∉ S, o x = x) :
  Perm.sign o = (-1 : ℤˣ) ^ k := by
 induction k generalizing S o with
 | zero =>
  have hS0:S = ∅ := card_eq_zero.mp ee
  rw[show o=1 from Equiv.ext fun x=>e6 x (hS0▸notMem_empty x),pow_zero,map_one]
 | succ k ih =>
  obtain⟨x,hx⟩:=card_pos.mp (by omega:0<S.card)
  rcases l x hx with⟨hy,e8,e9⟩
  let S':=(S.erase x).erase (o x)
  have hS'c:S'.card=2*k:=by rw[card_erase_of_mem (mem_erase.mpr ⟨e8,hy⟩),card_erase_of_mem hx];omega
  let t':Perm α := swap x (o x)*o
  have hτ'_eq:∀z,t' z = if z=x∨z=o x then z else o z:=fun z=>by
   by_cases Y:z=x
   · subst Y;simp only[t',true_or,↓reduceIte,Perm.coe_mul,comp_apply,swap_apply_right]
   · by_cases Z:z=o x
     · rw[Z];simp only[t',or_true,↓reduceIte,Perm.coe_mul,comp_apply,e9,swap_apply_left]
     · simp only[t',Y,Z,or_self,↓reduceIte,Perm.coe_mul,comp_apply]
       refine swap_apply_of_ne_of_ne (fun e=>Z ?_) (fun e=>Y (o.injective e))
       rw[←e,(l z (by by_contra hn;exact Y ((e6 z hn).symm.trans e))).2.2]
  rw[show o=swap x (o x)*t' from by
    dsimp only[t'];rw[←mul_assoc,Equiv.swap_mul_self,one_mul],map_mul,Perm.sign_swap e8.symm,
   ih S' t' hS'c (fun z hz=>by
    rcases mem_erase.mp hz with⟨Z,e7⟩
    rcases mem_erase.mp e7 with⟨Y,d9⟩
    have hz':t' z=o z:=by rw[hτ'_eq,if_neg (fun h=>h.elim Y Z)]
    have htz_ne:¬(o z=x∨o z=o x):=fun h =>
     h.elim (fun e=>Z (by rw[←(l z d9).2.2,e])) (fun e=>Y (o.injective e))
    refine⟨mem_erase.mpr ⟨fun e=>Y (o.injective (hz'.symm.trans e)),
     mem_erase.mpr ⟨fun e=>htz_ne (Or.inl (hz'▸e)),hz'.symm▸(l z d9).1⟩⟩,hz'.symm▸(l z d9).2.1,?_⟩
    rw[hz',hτ'_eq,if_neg htz_ne,(l z d9).2.2])
   (fun z hz=>by
    by_cases hxy:z=x∨z=o x
    · rw[hτ'_eq,if_pos hxy]
    · rw[hτ'_eq,if_neg hxy]
      exact e6 z fun d9=>hz (mem_erase.mpr ⟨fun e=>hxy (Or.inr e),
       mem_erase.mpr ⟨fun e=>hxy (Or.inl e),d9⟩⟩)),pow_succ,mul_comm]
private theorem cr {α : Type*} [Fintype α] [DecidableEq α]
  (l : Perm α) (Y : ∀ x : α, l x ≠ x ∧ l (l x) = x) {m : ℕ}
  (o : Fintype.card α = 2 * m) (Z : Odd m) :
  Perm.sign l = -1 := by
 rw[c4 m univ l (by rw[card_univ,o])
   (fun x _ => ⟨mem_univ _,Y x⟩) (fun x hx=>absurd (mem_univ x) hx)]
 exact Odd.neg_one_pow Z
private theorem cg {H : Type*} [Group H] [Fintype H]
  (d9 : Even (Fintype.card H)) : ∃ t : H, t ≠ 1 ∧ t * t = 1 := by
 classical
 let M:Finset H:=univ.filter (fun x:H=>x⁻¹ ≠ x)
 have hMeven:Even M.card:=by
  have hcl:∀(S:Finset H),(∀x∈S,x⁻¹∈S∧x⁻¹ ≠ x)→Even S.card:=by
   intro S;induction S using Finset.strongInduction with
   | H S ih =>
    intro hS
    by_cases he:S = ∅
    · rw[he,card_empty];exact Even.zero
    · obtain⟨x,hx⟩:=nonempty_iff_ne_empty.mpr he
      let T:=(S.erase x).erase x⁻¹
      have hsub:T ⊂ S:=Finset.ssubset_iff_subset_ne.mpr
       ⟨fun z hz=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
        fun e=>(notMem_erase x S) (Finset.mem_of_mem_erase (e.symm▸hx))⟩
      have hTc:S.card=T.card+2:=by
       have c1:T.card+1=(S.erase x).card :=
        card_erase_add_one (mem_erase.mpr ⟨(hS x hx).2,(hS x hx).1⟩)
       have c2:(S.erase x).card+1=S.card:=card_erase_add_one hx;omega
      rw[hTc]
      exact(ih T hsub fun z hz=>by
       rcases mem_erase.mp hz with⟨h1,o⟩
       rcases mem_erase.mp o with⟨h2,l⟩
       exact⟨mem_erase.mpr ⟨fun e=>h2 (inv_injective e),
        mem_erase.mpr ⟨fun e=>h1 (by rw[←e,inv_inv]),(hS z l).1⟩⟩,
        (hS z l).2⟩).add even_two
  exact hcl M fun x hx=>by
   have h:=(mem_filter.mp hx).2
   exact⟨mem_filter.mpr ⟨mem_univ _,fun e=>h (by rw[←e,inv_inv])⟩,h⟩
 let I:Finset H:=univ.filter (fun x:H=>¬x⁻¹ ≠ x)
 have hsum:M.card+I.card=Fintype.card H:=by
  simpa only[M,I,card_univ] using
   card_filter_add_card_filter_not (s:=(univ:Finset H)) (fun x:H=>x⁻¹ ≠ x)
 have h1I:(1:H)∈I:=mem_filter.mpr ⟨mem_univ 1,by simp⟩
 have hIge2:2≤I.card:=by
  have hpos:1≤I.card:=card_pos.mpr ⟨1,h1I⟩
  rcases d9 with⟨a,ha⟩;rcases hMeven with⟨b,hb⟩;omega
 obtain⟨t,ht⟩:=card_pos.mp (by
  rw[card_erase_of_mem h1I];omega:0<(I.erase 1).card)
 rcases mem_erase.mp ht with⟨Z,Y⟩
 have hinv:t⁻¹ = t:=Classical.not_not.mp (mem_filter.mp Y).2
 exact⟨t,Z,by rw[←mul_inv_cancel t];exact congrArg (t * ·) hinv.symm⟩
private theorem b5 {H : Type*} [Group H] [Fintype H] {m : ℕ}
  (d9 : Fintype.card H = 2 * m) (e8 : Odd m) :
  ∃ N : Subgroup H, N.Normal ∧ Nat.card N = m ∧
   (∃ t : H, t ∉ N) ∧ (∀ a b : H, a ∉ N → b ∉ N → a * b ∈ N) := by
 classical
 obtain⟨t,e7,e6⟩:=cg ⟨m,by rw[d9,two_mul]⟩
 let L:H →* Perm H :=
  { toFun:=fun g=>Equiv.mulLeft g
    map_one':=by ext x;exact one_mul x
    map_mul':=fun l o=>by ext x;exact mul_assoc l o x }
 let Y:H →* ℤˣ := Perm.sign.comp L
 have Z:Y t = -1:=cr (L t) (fun x=>⟨fun e=>e7 (mul_right_cancel (e.trans (one_mul x).symm)),
  by change t*(t*x)=x;rw[←mul_assoc,e6,one_mul]⟩) d9 e8
 have hunit:∀u:ℤˣ,u=1∨u = -1:=Int.units_eq_one_or
 have hmul_out:∀a b:H,a ∉ Y.ker→b ∉ Y.ker→a*b∈Y.ker:=fun a b ha hb=>by
  change Y (a*b)=1;rw[map_mul]
  rw[(hunit (Y a)).resolve_left ha,(hunit (Y b)).resolve_left hb];norm_num
 have htn:t ∉ Y.ker:=fun h=>by change Y t=1 at h;rw[Z]at h;cases h
 let NS:Finset H:=univ.filter (·∈Y.ker);let CS:Finset H:=univ.filter (· ∉ Y.ker)
 have hsum:NS.card+CS.card=2*m:=by rw[←d9,←card_univ];exact card_filter_add_card_filter_not _
 have heq:NS.card=CS.card:=card_bij (fun x _ => t*x)
  (fun x hx=>mem_filter.mpr ⟨mem_univ _,fun h=>htn (by
   have : t=(t*x)*x⁻¹:=by group
   rw[this];exact Y.ker.mul_mem h (Y.ker.inv_mem (mem_filter.mp hx).2))⟩)
  (fun _ _ _ _ e=>mul_left_cancel e)
  (fun y hy=>⟨t*y,mem_filter.mpr ⟨mem_univ _,
   hmul_out t y htn (mem_filter.mp hy).2⟩,by rw[←mul_assoc,e6,one_mul]⟩)
 exact⟨Y.ker,Y.normal_ker,by
   rw[Nat.card_eq_fintype_card,Fintype.card_subtype];change NS.card=m;omega,
  ⟨t,htn⟩,hmul_out⟩
private theorem cs {n : ℕ} {N : Subgroup (Perm (Fin n))} [Fintype N]
  (Y : Odd (Fintype.card N)) {g : Perm (Fin n)} (hg : g ∈ N) {x y : Fin n}
  (l : g x = y) (o : g y = x) : x = y := by
 have hpow:∀u:ℕ,((g^(2*u+1)) x)=y:=by
  intro u;induction u with
  | zero=>simpa only[mul_zero,zero_add,pow_one] using l
  | succ u ih =>
   rw[show 2*(u+1)+1=2+(2*u+1)from by omega,pow_add,sq];simp only[Perm.coe_mul,comp_apply,ih,o,l]
 rcases Y with⟨u,hu⟩
 have h1:(⟨g,hg⟩:N)^Fintype.card N=1:=pow_card_eq_one
 have hg1:g^(2*u+1)=1:=by rw[←hu];exact congrArg Subtype.val h1
 have:=hpow u;rwa[hg1,Perm.coe_one,id_eq]at this
private theorem cy {n : ℕ} (N : Subgroup (Perm (Fin n))) [Fintype N]
  [DecidablePred (· ∈ N)] (z : Fin n) :
  (univ.filter (fun y : Fin n => ∃ h ∈ N, h z = y)).card *
   (univ.filter (fun h : Perm (Fin n) => h ∈ N ∧ h z = z)).card =
  Fintype.card N := by
 classical
 let O:=univ.filter (fun y:Fin n => ∃h∈N,h z=y);let St:=univ.filter (fun h:Perm (Fin n)=>h∈N∧h z=z)
 let NS:=univ.filter (fun h:Perm (Fin n)=>h∈N)
 have hfib:∀y∈O,(NS.filter (fun h=>h z=y)).card=St.card:=fun y hy=>by
  rcases(mem_filter.mp hy).2 with⟨l,o,d9⟩
  refine card_bij (fun h _ => l⁻¹ * h) (fun h hh=>by
    rcases mem_filter.mp hh with⟨e9,e8⟩
    exact mem_filter.mpr ⟨mem_univ _,N.mul_mem (N.inv_mem o) (mem_filter.mp e9).2,
     by change l.symm (h z)=z;rw[e8,←d9,l.symm_apply_apply]⟩)
   (fun _ _ _ _ e=>mul_left_cancel e)
   (fun s hs=>by
    rcases(mem_filter.mp hs).2 with⟨e7,e6⟩
    exact⟨l*s,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
     N.mul_mem o e7⟩,by change l (s z)=y;rw[e6,d9]⟩,inv_mul_cancel_left l s⟩)
 have hpart:NS=O.biUnion (fun y=>NS.filter (fun h=>h z=y)):=by
  ext h;simp only[NS,O,mem_biUnion,mem_filter,mem_univ,true_and]
  exact⟨fun hh=>⟨h z,⟨h,hh,rfl⟩,hh,rfl⟩,fun⟨_,_,hh,_⟩=>hh⟩
 rw[Fintype.card_subtype,show(univ.filter (·∈N)).card=NS.card from rfl,hpart,
  card_biUnion (fun y1 _ y2 _ h=>disjoint_left.mpr fun g Y Z =>
   h ((mem_filter.mp Y).2.symm.trans (mem_filter.mp Z).2)),sum_congr rfl hfib,sum_const,smul_eq_mul]
private theorem bo {α : Type*} [Fintype α] (inst : AddCommGroup α) (a : α) :
  inst.toAddMonoid.nsmul (Fintype.card α) a = @Zero.zero α inst.toZero := by
 let _ : AddCommGroup α := inst;change Fintype.card α • a=0
 exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
private theorem cz {n : ℕ} (hn : 3 ≤ n) (e6 : Odd n) (z : Fin n) (G : Subgroup (Perm (Fin n))) :
    (Nat.card G = 2 * n ∧ IsGenerouslyTransitive G) ↔
      ∃ inst : AddCommGroup (Fin n), IsGenDihedralOf z inst G ∧
        ∀ inst' : AddCommGroup (Fin n), IsGenDihedralOf z inst' G → inst' = inst := by
  classical
  constructor
  · rintro⟨hcG,hgt⟩
    have hcG':Fintype.card G=2*n:=by rwa[←Nat.card_eq_fintype_card]
    rcases b5 hcG' e6 with⟨N0,hNnorm,hNc,⟨t0,ht0⟩,hmul_out⟩
    let N:Subgroup (Perm (Fin n)):=N0.map G.subtype
    have hmemN:∀g,g∈N↔∃hg : g∈G,(⟨g,hg⟩:G)∈N0:=fun g =>
      ⟨fun⟨⟨x,hx⟩,hm,e⟩=>by dsimp only[Subgroup.subtype_apply]at e;subst e;exact⟨hx,hm⟩,
       fun⟨hg,hm⟩=>⟨⟨g,hg⟩,hm,rfl⟩⟩
    have hcardN:Fintype.card N=n:=(Fintype.card_congr (α := N) (β := {x:G // x∈N0})
        { toFun:=fun x=>⟨⟨x.1,((hmemN x.1).mp x.2).1⟩,((hmemN x.1).mp x.2).2⟩
          invFun:=fun y=>⟨y.1.1,(hmemN y.1.1).mpr ⟨y.1.2,y.2⟩⟩
          left_inv:=fun _ => rfl
          right_inv:=fun _ => rfl }).trans (Nat.card_eq_fintype_card.symm.trans hNc)
    have hconjN:∀g∈G,∀h∈N,g*h*g⁻¹∈N:=fun g hg h hh=>by
      rcases(hmemN h).mp hh with⟨ee,hm⟩
      exact(hmemN _).mpr ⟨G.mul_mem (G.mul_mem hg ee) (G.inv_mem hg),
        hNnorm.conj_mem ⟨h,ee⟩ hm ⟨g,hg⟩⟩
    have houtN:∀a∈G,∀b∈G,a ∉ N→b ∉ N→a*b∈N:=fun a ha b hb na nb=>(hmemN _).mpr ⟨G.mul_mem ha hb,
        hmul_out ⟨a,ha⟩ ⟨b,hb⟩ (fun h=>na ((hmemN a).mpr ⟨ha,h⟩))
          (fun h=>nb ((hmemN b).mpr ⟨hb,h⟩))⟩
    let O:=univ.filter (fun y:Fin n => ∃h∈N,h z=y)
    have hO_eq:O.card=n:=by
      have hmul:=cy N z;rw[hcardN]at hmul
      have hcov:(univ:Finset (Fin n))⊆O∪O.image (fun y=>t0.1 y):=fun y _=>by
        obtain⟨g,hg,eg⟩:=hgt.1 z y
        by_cases hgN:g∈N
        · exact Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g,hgN,eg⟩)
        · have htn:t0.1 ∉ N:=fun h=>ht0 ((hmemN t0.1).mp h).2
          have htinv:(t0.1)⁻¹ ∉ N:=fun h=>htn (by simpa only[inv_inv] using N.inv_mem h)
          have hm:(t0.1)⁻¹ * g∈N:=houtN _ (G.inv_mem t0.2) g hg htinv hgN
          exact Finset.mem_union_right _ (mem_image.mpr ⟨((t0.1)⁻¹ * g) z,
            mem_filter.mpr ⟨mem_univ _,_,hm,rfl⟩,
            by change t0.1 (t0.1.symm (g z))=y;rw[apply_symm_apply,eg]⟩)
      have h2O:n≤2*O.card:=by
        have:=(card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
        rw[card_fin]at this;omega
      set s:=(univ.filter (fun h:Perm (Fin n)=>h∈N∧h z=z)).card
      have hs1:s=1:=by
        by_cases h0:s=0
        · rw[h0,mul_zero]at hmul;omega
        · by_cases h1:s=1
          · exact h1
          · by_cases h2:s=2
            · rw[h2]at hmul;rcases e6 with⟨u,hu⟩;omega
            · have h3:3*O.card≤O.card*s:=by
                rw[mul_comm];exact Nat.mul_le_mul_left _ (by omega)
              rw[hmul]at h3;omega
      rw[hs1,mul_one]at hmul;exact hmul
    have hreg:∀y:Fin n,∃h∈N,h z=y∧∀h'∈N,h' z=y→h'=h:=by
      have hOuniv:O=univ:=eq_of_subset_of_card_le (subset_univ O) (by rw[card_fin,hO_eq])
      have hst1:(univ.filter (fun h:Perm (Fin n)=>h∈N∧h z=z)).card=1:=by
        have hm:=cy N z;rw[hcardN,hO_eq]at hm
        exact Nat.eq_of_mul_eq_mul_left (by omega) (hm.trans (mul_one n).symm)
      intro y;have hy:y∈O:=hOuniv.symm▸mem_univ y
      rcases(mem_filter.mp hy).2 with⟨h,hh,e8⟩
      refine⟨h,hh,e8,fun h' ek e7 => ?_⟩
      rcases card_eq_one.mp hst1 with⟨w,hw⟩
      have m1:(1:Perm (Fin n))∈({w}:Finset _):=hw▸mem_filter.mpr ⟨mem_univ _,N.one_mem,rfl⟩
      have m2:h⁻¹ * h'∈({w}:Finset _):=hw▸mem_filter.mpr ⟨mem_univ _,N.mul_mem (N.inv_mem hh) ek,by
          change h.symm (h' z)=z;rw[e7,←e8,h.symm_apply_apply]⟩
      have he1:h⁻¹ * h'=1:=(mem_singleton.mp m2).trans (mem_singleton.mp m1).symm
      calc h'=h*(h⁻¹ * h'):=(mul_inv_cancel_left h h').symm
        _ = h:=by rw[he1,mul_one]
    choose ν Z using hreg
    have h7 : ν z=1:=((Z z).2.2 1 N.one_mem rfl).symm
    have hν_mul:∀a b,ν (ν a b) = ν a * ν b:=fun a b =>
      ((Z (ν a b)).2.2 (ν a * ν b) (N.mul_mem (Z a).1 (Z b).1)
        (by change ν a (ν b z) = ν a b;rw[(Z b).2.1])).symm
    have hτ_ex:∃ τ∈G,τ ∉ N ∧ τ z=z ∧ τ * τ = 1:=by
      have htn:t0.1 ∉ N:=fun h=>ht0 ((hmemN t0.1).mp h).2;let τ := (ν (t0.1 z))⁻¹ * t0.1
      have htG : τ∈G:=G.mul_mem (G.inv_mem ((hmemN _).mp (Z (t0.1 z)).1).1) t0.2
      have q0 : τ ∉ N:=fun h=>htn (by
        have he:t0.1 = ν (t0.1 z) * τ := (mul_inv_cancel_left _ _).symm
        rw[he];exact N.mul_mem (Z (t0.1 z)).1 h)
      have htz : τ z=z:=(ν (t0.1 z)).injective (by
        change ν (t0.1 z) ((ν (t0.1 z)).symm (t0.1 z)) = _
        rw[apply_symm_apply,(Z (t0.1 z)).2.1])
      have ht2 : τ * τ = 1:=((Z z).2.2 (τ * τ) (houtN τ htG τ htG q0 q0)
        (by change τ (τ z)=z;rw[htz,htz])).trans h7
      exact⟨τ,htG,q0,htz,ht2⟩
    rcases hτ_ex with⟨τ,htG,q0,htz,ht2⟩
    have q4 : τ⁻¹ = τ := mul_left_cancel (a := τ) (by rw[mul_inv_cancel,ht2])
    have hinv_conj:∀a:Fin n,τ * ν a * τ = (ν a)⁻¹:=fun a=>by
      by_cases haz:a=z
      · rw[haz,h7,mul_one,ht2,inv_one]
      · obtain⟨g,hg,eh,ef⟩:=hgt.2 z a (Ne.symm haz)
        have hgN:g ∉ N:=fun h=>haz (cs (by rwa[hcardN]) h eh ef).symm
        have hgtN:g * τ∈N:=houtN g hg τ htG hgN q0
        have hgt_eq:g * τ = ν a:=(Z a).2.2 (g * τ) hgtN (by change g (τ z)=a;rw[htz,eh])
        have hg_eq:g = ν a * τ:=by
          calc g=(g * τ) * τ:=by rw[mul_assoc,ht2,mul_one]
            _ = ν a * τ:=by rw[hgt_eq]
        have h9 : τ a=(ν a)⁻¹ z:=by
          have hz_eq : ν a (τ a)=z:=by rw[←ef,hg_eq];rfl
          exact((ν a).symm_apply_apply (τ a)).symm.trans (congrArg (ν a).symm hz_eq)
        have hcN : τ * ν a * τ∈N:=by have:=hconjN τ htG (ν a) (Z a).1;rwa[q4]at this
        exact((Z ((ν a)⁻¹ z)).2.2 (τ * ν a * τ) hcN
          (by change τ (ν a (τ z)) = _;rw[htz,(Z a).2.1,h9])).trans
          ((Z ((ν a)⁻¹ z)).2.2 (ν a)⁻¹ (N.inv_mem (Z a).1) rfl).symm
    have hcommN:∀a b:Fin n,ν a * ν b = ν b * ν a:=fun a b=>inv_injective (by
      rw[←hν_mul a b,←hinv_conj (ν a b),hν_mul,mul_inv_rev,←hinv_conj a,←hinv_conj b]
      simp only[mul_assoc];rw[←mul_assoc τ τ,ht2,one_mul])
    let nsN:ℕ→Fin n→Fin n:=fun k a=>Nat.rec z (fun _ r => ν r a) k
    let ngN:Fin n→Fin n:=fun a=>(ν a)⁻¹ z
    let inst:AddCommGroup (Fin n) :=
      { add:=fun a b => ν a b
        add_assoc:=fun a b c=>by change ν (ν a b) c = ν a (ν b c);rw[hν_mul];rfl
        zero:=z
        zero_add:=fun a=>by change ν z a=a;rw[h7];rfl
        add_zero:=fun a=>(Z a).2.1
        neg:=ngN
        sub:=fun a b => ν a (ngN b)
        sub_eq_add_neg:=fun _ _ => rfl
        neg_add_cancel:=fun a=>by
          change ν ((ν a)⁻¹ z) a=z
          have he : ν ((ν a)⁻¹ z)=(ν a)⁻¹ :=
            ((Z ((ν a)⁻¹ z)).2.2 (ν a)⁻¹ (N.inv_mem (Z a).1) rfl).symm
          rw[he];exact(ν a).injective (by
            change ν a ((ν a).symm a) = _;rw[apply_symm_apply,(Z a).2.1])
        add_comm:=fun a b=>by
          change ν a b = ν b a;have : (ν a * ν b) z=(ν b * ν a) z:=by rw[hcommN]
          simpa only[Perm.coe_mul,comp_apply,(Z b).2.1,(Z a).2.1] using this
        nsmul:=nsN,nsmul_zero:=fun _ => rfl,nsmul_succ:=fun _ _ => rfl
        zsmul:=fun m a=>match m with
          | Int.ofNat k=>nsN k a|Int.negSucc k=>ngN (nsN (k+1) a)
        zsmul_zero':=fun _ => rfl,zsmul_succ':=fun _ _ => rfl
        zsmul_neg':=fun _ _ => rfl }
    have hτ_all:∀x:Fin n,τ x=(ν x)⁻¹ z:=fun x=>by
      have:=congrArg (fun p:Perm (Fin n)=>p z) (hinv_conj x)
      simpa only[Perm.coe_mul,comp_apply,htz,(Z x).2.1] using this
    have hdih:IsGenDihedralOf z inst G:=by
      refine⟨rfl,fun g=>⟨fun hg => ?_,?_⟩⟩
      · by_cases hgN:g∈N
        · left;refine⟨g z,fun x => ?_⟩
          conv_lhs=>rw[(Z (g z)).2.2 g hgN rfl]
          rfl
        · right;refine⟨g z,fun x => ?_⟩
          have he:g * τ = ν (g z):=(Z (g z)).2.2 (g * τ) (houtN g hg τ htG hgN q0)
            (by change g (τ z)=g z;rw[htz])
          have hg_eq:g = ν (g z) * τ:=by rw[←he,mul_assoc,ht2,mul_one]
          exact(show g x=(ν (g z) * τ) x from congrArg (fun p:Perm (Fin n)=>p x)
            hg_eq).trans (congrArg (ν (g z)) (hτ_all x))
      · rintro(⟨a,ha⟩|⟨a,ha⟩)
        · rw[show g = ν a from Equiv.ext ha];exact((hmemN _).mp (Z a).1).1
        · have he:g = ν a * τ := Equiv.ext fun x=>(ha x).trans (congrArg (ν a) (hτ_all x).symm)
          rw[he];exact G.mul_mem ((hmemN _).mp (Z a).1).1 htG
    refine⟨inst,hdih,fun inst' ⟨e7,hiff'⟩=>cl inst' inst fun a b => ?_⟩
    let add':=@HAdd.hAdd (Fin n) (Fin n) (Fin n) (@instHAdd (Fin n) inst'.toAdd)
    let tr':Fin n→Perm (Fin n):=fun c=>@Equiv.addLeft (Fin n) inst'.toAddGroup c
    have htrG:∀c,tr' c∈G:=fun c=>(hiff' (tr' c)).mpr (Or.inl ⟨c,fun _ => rfl⟩)
    have hsqN:∀g∈G,g*g∈N:=fun g hg =>
      if h:g∈N then N.mul_mem h h else houtN g hg g hg h h
    have hpow_tr:∀(k:ℕ) (c x:Fin n),((tr' c)^k) x=add' (inst'.toAddMonoid.nsmul k c) x:=by
      intro k c;induction k with
      | zero =>
        intro x
        exact(inst'.zero_add x).symm.trans
          (congrArg (fun t=>add' t x) (inst'.nsmul_zero c).symm)
      | succ k ih =>
        intro x;rw[pow_succ'];change add' c (((tr' c)^k) x) = _;rw[ih x]
        refine Eq.trans ?_ (congrArg (fun t=>add' t x) (inst'.nsmul_succ k c).symm)
        exact(inst'.add_assoc c (inst'.toAddMonoid.nsmul k c) x).symm.trans
          (congrArg (fun t=>add' t x) (inst'.add_comm c (inst'.toAddMonoid.nsmul k c)))
    have hord_n:(tr' a)^n=1:=Equiv.ext fun x=>by
      have hc0:=bo inst' a;rw[Fintype.card_fin]at hc0
      rw[hpow_tr];change add' (inst'.toAddMonoid.nsmul n a) x=x;rw[hc0];exact inst'.zero_add x
    have htrN:tr' a∈N:=by
      rcases e6 with⟨u,hu⟩
      have hsq_eq:tr' a=((tr' a)^(u+1))*((tr' a)^(u+1)):=by
        rw[←pow_add,show(u+1)+(u+1)=n+1 from by omega,pow_succ,hord_n,one_mul]
      rw[hsq_eq];exact hsqN _ (G.pow_mem (htrG a) (u+1))
    have htr_eq:tr' a = ν a:=(Z a).2.2 (tr' a) htrN (by
      change add' a z=a;rw[←e7];exact @add_zero (Fin n) inst'.toAddZeroClass a)
    exact congrArg (fun g:Perm (Fin n)=>g b) htr_eq
  · have hrev:∀{α : Type} [Fintype α] [DecidableEq α] (inst:AddCommGroup α)
        (d9:Fintype.card α = n) (l:Subgroup (Perm α)),
        (∀g:Perm α,g∈l↔(∃a : α,∀x : α,g x = @HAdd.hAdd α α α (@instHAdd α inst.toAdd) a x) ∨
          (∃a : α,∀x : α,g x =
            @HAdd.hAdd α α α (@instHAdd α inst.toAdd) a (@Neg.neg α inst.toNeg x))) →
        Nat.card l=2*n∧((∀x y : α,∃g∈l,g x=y)∧∀x y : α,x≠y→∃g∈l,g x=y∧g y=x):=by
      intro α _ _ inst d9 l hiff;let _ : AddCommGroup α := inst
      have hno2:∀x : α,x+x=0→x=0:=fun x h2=>by
        have hmul2:∀k:ℕ,(2*k) • x=0:=by
          intro k;induction k with
          | zero=>simp only[mul_zero,zero_nsmul]
          | succ k ih=>rw[Nat.mul_succ,add_nsmul,ih,zero_add,two_nsmul,h2]
        rcases e6 with⟨u,hu⟩
        have hc0:n • x=0:=d9▸bo inst x;rwa[hu,add_nsmul,hmul2 u,zero_add,one_nsmul]at hc0
      let emb:Bool × α → Perm α:=fun p =>
        if p.1 then
          { toFun:=fun x=>p.2 + -x,invFun:=fun x=>p.2 + -x
            left_inv:=fun x=>by dsimp only;abel,right_inv:=fun x=>by dsimp only;abel }
        else Equiv.addLeft p.2
      have e9:Injective emb:=by
        rintro⟨o,a₁⟩ ⟨Y,a₂⟩ he
        have h0:=congrArg (fun g:Perm α => g 0) he
        obtain⟨w,hw⟩:=card_pos.mp (by
          rw[card_erase_of_mem (mem_univ (0 : α)),card_univ,d9]
          omega:0<(univ.erase (0 : α)).card)
        have hwn:w≠0:=(mem_erase.mp hw).1;have h1:=congrArg (fun g:Perm α => g w) he
        cases o<;>cases Y
        · simp only[emb,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,add_zero]at h0;rw[h0]
        · simp only[emb,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,coe_fn_mk,
            add_zero,neg_zero]at h0 h1
          rw[h0]at h1
          exact absurd (hno2 w (by
            calc w+w=(a₂ + w)-(a₂ + -w):=by abel
              _ = 0:=by rw[h1,sub_self])) hwn
        · simp only[emb,Bool.false_eq_true,↓reduceIte,Equiv.coe_addLeft,coe_fn_mk,
            add_zero,neg_zero]at h0 h1
          rw[h0]at h1
          exact absurd (hno2 w (by
            calc w+w=(a₂ + w)-(a₂ + -w):=by abel
              _ = 0:=by rw[h1,sub_self])) hwn
        · simp only[emb,↓reduceIte,coe_fn_mk,neg_zero,add_zero]at h0;rw[h0]
      have hset:univ.filter (·∈l)=univ.map ⟨emb,e9⟩:=by
        ext g;simp only[mem_filter,mem_univ,true_and,Finset.mem_map,Embedding.coeFn_mk,hiff]
        refine⟨?_,fun⟨⟨b,a⟩,he⟩=>he ▸ by
          cases b<;>[exact Or.inl ⟨a,fun _ => rfl⟩;exact Or.inr ⟨a,fun _ => rfl⟩]⟩
        rintro(⟨a,ha⟩|⟨a,ha⟩)
        · exact⟨(false,a),Equiv.ext fun x=>(ha x).symm⟩
        · exact⟨(true,a),Equiv.ext fun x=>(ha x).symm⟩
      have hcG:Nat.card l=2*n:=by
        rw[Nat.card_eq_fintype_card,Fintype.card_subtype,hset,card_map,card_univ,
          Fintype.card_prod,Fintype.card_bool,d9]
      have hsw:∀x y : α,∃g∈l,g x=y∧g y=x:=fun x y =>
        ⟨emb (true,x+y),(hiff _).mpr (Or.inr ⟨x+y,fun _ => rfl⟩),
          by change(x+y) + -x=y;abel,by change(x+y) + -y=x;abel⟩
      exact⟨hcG,fun x y => let ⟨g,hg,h1,_⟩:=hsw x y;⟨g,hg,h1⟩,fun x y _ => hsw x y⟩
    rintro⟨inst,⟨_,hiff⟩,_⟩
    exact hrev inst (Fintype.card_fin n) G (by simpa only[sub_eq_add_neg] using hiff)
private theorem b7 (s : ℕ) (hs : 4 ≤ s) : ∃ G : Subgroup (Perm (Fin (2 ^ s))),
      Nat.card G = 2 * 2 ^ s ∧ IsGenerouslyTransitive G ∧
      (∃ A, IsSimpleURS (2 ^ s) 2 A) ∧ ¬ IsAbstractGenDihedral G := by
  classical
  let V:=Fin s→ZMod 2;have htwo:∀v:V,v+v=0:=fun v=>funext fun i=>bC (v i)
  let i0:Fin s:=⟨0,by omega⟩;let i1:Fin s:=⟨1,by omega⟩
  let i2:Fin s:=⟨2,by omega⟩;let i3:Fin s:=⟨3,by omega⟩
  let σ : Fin s→Fin s:=fun i =>
    if i.1=0 then i1 else if i.1=1 then i0 else if i.1=2 then i3
    else if i.1=3 then i2 else i
  have q0:∀i:Fin s,σ (σ i)=i:=fun i=>by
    dsimp only[σ]
    by_cases c0:i.1=0
    · simp only[c0,↓reduceIte,i1];exact Fin.ext c0.symm
    · by_cases c1:i.1=1
      · simp only[c1,↓reduceIte,i0];exact Fin.ext c1.symm
      · by_cases c2:i.1=2
        · simp only[c2,↓reduceIte,i3];exact Fin.ext c2.symm
        · by_cases c3:i.1=3
          · simp only[c3,↓reduceIte,i2];exact Fin.ext c3.symm
          · simp only[c0,c1,c2,c3,↓reduceIte]
  let sw:V→V:=fun v i=>v (σ i);have hsw2:∀v,sw (sw v)=v:=fun v=>funext fun i=>congrArg v (q0 i)
  have hsw_add:∀u v,sw (u+v)=sw u+sw v:=fun _ _ => rfl
  have hsw0:sw 0=0:=rfl
  obtain⟨e⟩:Nonempty (V≃Fin (2^s)):=⟨Fintype.equivOfCardEq (by
    simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin])⟩
  have hact_ex:∃act : Bool×V→Perm (Fin (2^s)),(∀l q8 o v2,act (l,q8)*act (o,v2) =
        act (xor l o,q8 + if l then sw v2 else v2)) ∧
      act (false,0)=1∧Injective act ∧
      (∀x y:Fin (2^s),act (false,e.symm x+e.symm y) x=y∧act (false,e.symm x+e.symm y) y=x):=by
    let act0:Bool×V→Perm (Fin (2^s)):=fun⟨b,v⟩ =>
      let p:Perm V :=
        { toFun:=fun x=>v + if b then sw x else x
          invFun:=fun x=>if b then sw (v+x)else v+x
          left_inv:=fun x=>by
            cases b <;>
              simp only[Bool.false_eq_true,↓reduceIte,←add_assoc,htwo,zero_add,hsw2]
          right_inv:=fun x=>by
            cases b<;>simp only[Bool.false_eq_true,↓reduceIte,hsw_add,hsw2,←add_assoc,
              htwo,zero_add] }
      e.symm.trans (p.trans e)
    refine⟨act0,fun l q8 o v2=>Equiv.ext fun x=>by
        cases l<;>cases o <;>
          simp only[act0,Bool.false_eq_true,Bool.bne_false,Bool.bne_true,Bool.not_false,
            Bool.not_true,↓reduceIte,Perm.coe_mul,comp_apply,trans_apply,
            coe_fn_mk,symm_apply_apply,hsw_add,hsw2,add_assoc],
      Equiv.ext fun x=>by
        simp only[act0,Bool.false_eq_true,↓reduceIte,zero_add,trans_apply,
          coe_fn_mk,apply_symm_apply,Perm.one_apply],
      fun⟨l,q8⟩ ⟨o,v2⟩ h => ?_,fun x y=>⟨?_,?_⟩⟩
    · have h0:q8=v2:=by
        have:=congrArg (fun p:Perm (Fin (2^s))=>e.symm (p (e 0))) h
        cases l<;>cases o <;>
          simpa only[act0,Bool.false_eq_true,↓reduceIte,trans_apply,coe_fn_mk,
            symm_apply_apply,hsw0,add_zero] using this
      subst h0
      have htf:act0 (true,q8)=act0 (false,q8)→False:=fun h'=>by
        let u:V:=fun i=>if i=i0 then 1 else 0
        have eq1:=add_left_cancel (a:=q8) (by
          simpa only[act0,Bool.false_eq_true,↓reduceIte,trans_apply,coe_fn_mk,
            symm_apply_apply] using
            congrArg (fun p:Perm (Fin (2^s))=>e.symm (p (e u))) h')
        have c:=congrFun eq1 i0;dsimp only[u,sw]at c
        rw[show σ i0=i1 from rfl,
          if_neg (show i1≠i0 from fun k=>by cases congrArg Fin.val k),if_pos rfl]at c
        exact one_ne_zero c.symm
      cases l<;>cases o
      · rfl
      · exact(htf h.symm).elim
      · exact(htf h).elim
      · rfl
    · simp only[act0,Bool.false_eq_true,↓reduceIte,trans_apply,coe_fn_mk]
      exact(congrArg e (by rw[add_comm (e.symm x),add_assoc,htwo,add_zero])).trans
        (e.apply_symm_apply y)
    · simp only[act0,Bool.false_eq_true,↓reduceIte,trans_apply,coe_fn_mk]
      exact(congrArg e (by rw[add_assoc,htwo,add_zero])).trans (e.apply_symm_apply x)
  rcases hact_ex with⟨act,d9,e6,e7,e8⟩
  let G:Subgroup (Perm (Fin (2^s))) :=
    { carrier:={g|∃p,act p=g}
      one_mem':=⟨(false,0),e6⟩
      mul_mem':=by rintro _ _ ⟨⟨l,q8⟩,rfl⟩ ⟨⟨o,v2⟩,rfl⟩;exact⟨_,(d9 l q8 o v2).symm⟩
      inv_mem':=by
        rintro _ ⟨⟨b,v⟩,rfl⟩
        refine⟨(b,if b then sw v else v),mul_right_cancel (b:=act (b,v)) ?_⟩
        rw[d9,inv_mul_cancel]
        cases b
        · rw[show xor false false=false from rfl,if_neg Bool.false_ne_true,htwo,e6]
        · rw[show xor true true=false from rfl,if_pos rfl,htwo,e6] }
  have hcG:Nat.card G=2*2^s:=by
    rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
    have hs':univ.filter (·∈G)=univ.map ⟨act,e7⟩:=by
      ext g;simp only[mem_filter,mem_univ,true_and,Finset.mem_map,Embedding.coeFn_mk];rfl
    rw[hs',card_map,card_univ,Fintype.card_prod,Fintype.card_bool]
    simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have hsw_pt:∀x y:Fin (2^s),∃g∈G,g x=y∧g y=x:=fun x y =>
    ⟨act (false,e.symm x+e.symm y),⟨_,rfl⟩,(e8 x y).1,(e8 x y).2⟩
  have hgt:IsGenerouslyTransitive G :=
    ⟨fun x y => let ⟨g,hg,h1,_⟩:=hsw_pt x y;⟨g,hg,h1⟩,fun x y _ => hsw_pt x y⟩
  have hn2:2≤2^s:=le_trans (by norm_num:2≤2^4) (Nat.pow_le_pow_right (by omega) hs)
  refine⟨G,hcG,hgt,aM hn2 G hcG hgt,?_⟩
  rintro⟨N,t,hidx,hab,htN,htt,hinv⟩
  have hcN:Nat.card N=2^s:=by
    have hmul_idx:=Subgroup.card_mul_index N;rw[hidx,hcG,mul_comm]at hmul_idx
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_idx
  let mkG:Bool×V→G:=fun p=>⟨act p,p,rfl⟩
  have hmk_bij:Bijective mkG :=
    ⟨fun _ _ h=>e7 (congrArg Subtype.val h),fun⟨_,p,hp⟩=>⟨p,Subtype.ext hp⟩⟩
  let P:Finset (Bool×V):=univ.filter (fun p=>mkG p∈N)
  have hPc:P.card=2^s:=by
    rw[←hcN,Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact card_bij (fun p _ => mkG p) (fun p hp=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h=>hmk_bij.1 h)
      (fun g hg => let ⟨p,hp⟩:=hmk_bij.2 g
        ⟨p,mem_filter.mpr ⟨mem_univ _,hp.symm▸(mem_filter.mp hg).2⟩,hp⟩)
  let e0:V:=fun i=>if i=i0 then 1 else 0
  have Z : σ i1=i0:=rfl;have q4 : σ i3=i2:=rfl
  by_cases hex_t:∃q7 : V,mkG (true,q7)∈N
  · rcases hex_t with⟨q7,Y⟩
    let Pf:Finset V:=univ.filter (fun w=>mkG (false,w)∈N)
    let Pt:Finset V:=univ.filter (fun w=>mkG (true,w)∈N)
    have hPsum:P.card=Pf.card+Pt.card:=by
      rw[card_filter,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,card_filter,card_filter]
    have hfix:∀w∈Pf,w i0=w i1∧w i2=w i3:=fun w hw=>by
      have hc:=congrArg Subtype.val (hab _ Y _ (mem_filter.mp hw).2)
      change act (true,q7)*act (false,w)=act (false,w)*act (true,q7) at hc;rw[d9,d9]at hc
      have hsw_w:sw w=w:=add_left_cancel ((Prod.mk.inj (e7 hc)).2.trans (add_comm w q7))
      exact⟨by have:=congrFun hsw_w i1;dsimp only[sw]at this;rwa[Z]at this,
        by have:=congrFun hsw_w i3;dsimp only[sw]at this;rwa[q4]at this⟩
    have hPf_le:Pf.card≤2^(s-2):=by
      let proj:V→(Fin (s-2)→ZMod 2):=fun w j =>
        if j.1=0 then w i0 else if j.1=1 then w i2 else w ⟨j.1+2,by omega⟩
      have hpi:Set.InjOn proj Pf:=fun q9 q5 qa q6 he=>funext fun i=>by
        rcases(by omega : i.1=0 ∨ i.1=1 ∨ i.1=2 ∨ i.1=3 ∨ 4 ≤ i.1)with c|c|c|c|c
        · rw[show i=i0 from Fin.ext c];exact congrFun he ⟨0,by omega⟩
        · rw[show i=i1 from Fin.ext c,←(hfix q9 q5).1,←(hfix qa q6).1]
          exact congrFun he ⟨0,by omega⟩
        · rw[show i=i2 from Fin.ext c];exact congrFun he ⟨1,by omega⟩
        · rw[show i=i3 from Fin.ext c,←(hfix q9 q5).2,←(hfix qa q6).2]
          exact congrFun he ⟨1,by omega⟩
        · have hj:=congrFun he ⟨i.1-2,by omega⟩;dsimp only[proj]at hj
          have n0:i.1-2≠0:=by omega
          have n1:i.1-2≠1:=by omega
          have ei:(⟨i.1-2+2,by omega⟩:Fin s)=i:=Fin.ext (by dsimp only;omega)
          simp only[n0,n1,↓reduceIte,ei]at hj;exact hj
      calc Pf.card≤Fintype.card (Fin (s-2)→ZMod 2):=(card_image_of_injOn hpi).symm▸card_le_univ _
        _ = 2^(s-2):=by rw[Fintype.card_fun,ZMod.card,Fintype.card_fin]
    have hPt_le:Pt.card≤Pf.card:=card_le_card_of_injOn (fun w=>q7+sw w)
      (fun w hw=>mem_filter.mpr ⟨mem_univ _,by
        have hm:=N.mul_mem Y (mem_filter.mp hw).2
        have he:mkG (true,q7)*mkG (true,w)=mkG (false,q7+sw w):=Subtype.ext (d9 true q7 true w)
        rwa[←he]⟩)
      (fun q9 _ qa _ he=>by
        have:=congrArg sw (add_left_cancel he);rwa[hsw2,hsw2]at this)
    have h2s:2^s=4*2^(s-2):=by
      have hs2:s=s-2+2:=by omega
      conv_lhs=>rw[hs2]
      rw[pow_add];ring
    have:=Nat.two_pow_pos (s-2);omega
  · have hPsub:P⊆univ.map ⟨fun w:V=>(false,w),fun _ _ e=>(Prod.mk.inj e).2⟩:=by
      rintro⟨b,w⟩ hp
      cases b
      · exact Finset.mem_map.mpr ⟨w,mem_univ w,rfl⟩
      · exact absurd (mem_filter.mp hp).2 fun h=>hex_t ⟨w,h⟩
    have hPeq:=eq_of_subset_of_card_le hPsub (by
      rw[hPc,card_map,card_univ]
      simp only[V,Fintype.card_fun,ZMod.card,Fintype.card_fin,le_rfl])
    have hfN:∀w:V,mkG (false,w)∈N:=fun w=>by
      have hwP:(false,w)∈P:=by rw[hPeq];exact Finset.mem_map.mpr ⟨w,mem_univ w,rfl⟩
      exact(mem_filter.mp hwP).2
    have he0N:mkG (false,e0)∈N:=hfN e0
    obtain⟨⟨bt,vt⟩,rfl⟩:=hmk_bij.2 t
    have hbt:bt=true:=by
      cases bt
      · exact absurd (hfN vt) htN
      · rfl
    subst hbt
    have hsq:mkG (false,e0)*mkG (false,e0)=1:=Subtype.ext (by
      change act (false,e0)*act (false,e0)=1
      rw[d9];simp only[Bool.bne_false,Bool.false_eq_true,↓reduceIte,htwo,e6])
    have he0_inv:(mkG (false,e0))⁻¹ = mkG (false,e0) :=
      mul_left_cancel (a:=mkG (false,e0)) (by rw[mul_inv_cancel,hsq])
    have htat:=congrArg Subtype.val (hinv _ he0N);rw[he0_inv]at htat
    change act (true,vt)*act (false,e0)*act (true,vt)=act (false,e0) at htat;rw[d9,d9]at htat
    have heq:vt+sw e0+sw vt=e0:=(Prod.mk.inj (e7 htat)).2
    have htv:act (true,vt)*act (true,vt)=act (false,0):=(congrArg Subtype.val htt).trans e6.symm
    rw[d9]at htv;have hvt0:vt+sw vt=0:=(Prod.mk.inj (e7 htv)).2
    have hsw_e0:sw e0=e0:=by
      calc sw e0=(vt+sw vt)+sw e0:=by rw[hvt0,zero_add]
        _ = vt+sw e0+sw vt:=by abel
        _ = e0:=heq
    have hc1:=congrFun hsw_e0 i1;dsimp only[sw,e0]at hc1
    rw[Z,if_pos rfl,if_neg (show i1≠i0 from fun k=>by cases congrArg Fin.val k)]at hc1
    exact one_ne_zero hc1
end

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
  refine⟨fun n k hn hk G hcG => ?_,fun n hn hod z G=>cz hn hod z G,b7⟩
  classical
  let S:Finset (Equiv.Perm (Fin n)):=Finset.univ.filter (·∈G)
  have hSc:S.card=k*n:=by rw[←Fintype.card_subtype,←Nat.card_eq_fintype_card,hcG]
  have hmem:S∈simpleURSSets n k↔IsSetURS S:=by
    simp only[simpleURSSets,Finset.mem_filter,Finset.mem_univ,true_and,hSc]
  have hseq:(@Finset.filter (Equiv.Perm (Fin n)) (·∈G) (Classical.decPred _) Finset.univ) =
      S:=by ext g;simp only[S,Finset.mem_filter]
  dsimp only;rw[hseq,hmem]
  refine⟨fun hS => ?_,fun hgt=>aH G hgt⟩
  have hsw:∀x y:Fin n,x≠y→∃g∈G,g x=y∧g y=x:=fun x y hxy=>by
    have hpos:0<(S.filter (fun g=>g x=x∧g y=y)).card:=Finset.card_pos.mpr
      ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 1,G.one_mem⟩,rfl,rfl⟩⟩
    rw[hS x y hxy x y]at hpos
    obtain⟨g,hg⟩:=Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hg with⟨hgS,h1,h2⟩
    exact⟨g,(Finset.mem_filter.mp hgS).2,h1,h2⟩
  exact⟨fun x y=>if h:x=y then⟨1,G.one_mem,h⟩
    else let ⟨g,hg,h1,_⟩:=hsw x y h;⟨g,hg,h1⟩,hsw⟩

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
  classical
  intro n k hn hmod hod
  have hno:¬∃G : Subgroup (Equiv.Perm (Fin n)),Nat.card G=k*n∧IsGenerouslyTransitive G:=by
    rintro⟨G,hcG,hgt⟩
    let m:ℕ:=k*(n/2);have hod_m:Odd m:=Odd.mul hod ⟨(n/2)/2,by omega⟩
    have hcG':Fintype.card G=2*m:=by
      rw[←Nat.card_eq_fintype_card,hcG];dsimp only[m]
      rw[←mul_assoc,mul_comm 2 k,mul_assoc,show 2*(n/2)=n from by omega]
    rcases b5 hcG' hod_m with⟨N₀,hNnorm,hNc,⟨t₀,ht₀⟩,hmul_out⟩
    let N:Subgroup (Equiv.Perm (Fin n)):=N₀.map G.subtype
    have hmemN:∀g,g∈N↔∃hg : g∈G,(⟨g,hg⟩:G)∈N₀:=fun g =>
      ⟨fun⟨⟨x,hx⟩,hm,e⟩=>by dsimp only[Subgroup.subtype_apply]at e;subst e;exact⟨hx,hm⟩,
       fun⟨hg,hm⟩=>⟨⟨g,hg⟩,hm,rfl⟩⟩
    have hcardN:Fintype.card N=m:=(Fintype.card_congr (α := N) (β := {x:G // x∈N₀})
        { toFun:=fun x=>⟨⟨x.1,((hmemN x.1).mp x.2).1⟩,((hmemN x.1).mp x.2).2⟩
          invFun:=fun y=>⟨y.1.1,(hmemN y.1.1).mpr ⟨y.1.2,y.2⟩⟩
          left_inv:=fun _ => rfl
          right_inv:=fun _ => rfl }).trans (Nat.card_eq_fintype_card.symm.trans hNc)
    have houtN:∀a∈G,∀b∈G,a ∉ N→b ∉ N→a*b∈N:=fun a ha b hb na nb=>(hmemN _).mpr ⟨G.mul_mem ha hb,
        hmul_out ⟨a,ha⟩ ⟨b,hb⟩ (fun h=>na ((hmemN a).mpr ⟨ha,h⟩))
          (fun h=>nb ((hmemN b).mpr ⟨hb,h⟩))⟩
    have hconjN:∀g∈G,∀h∈N,g*h*g⁻¹∈N:=fun g hg h hh=>by
      rcases(hmemN h).mp hh with⟨hhG,hm⟩
      exact(hmemN _).mpr ⟨G.mul_mem (G.mul_mem hg hhG) (G.inv_mem hg),
        hNnorm.conj_mem ⟨h,hhG⟩ hm ⟨g,hg⟩⟩
    let z:Fin n:=⟨0,by omega⟩;let O:=Finset.univ.filter (fun y:Fin n => ∃h∈N,h z=y)
    have hcov:(Finset.univ:Finset (Fin n))⊆O∪O.image (fun y=>t₀.1 y):=fun y _=>by
      obtain⟨g,hg,hgy⟩:=hgt.1 z y
      by_cases hgN:g∈N
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hgN,hgy⟩)
      · have htn:t₀.1 ∉ N:=fun h=>ht₀ ((hmemN t₀.1).mp h).2
        have htinv:(t₀.1)⁻¹ ∉ N:=fun h=>htn (by simpa only[inv_inv] using N.inv_mem h)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((t₀.1)⁻¹ * g) z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,houtN _ (G.inv_mem t₀.2) g hg htinv hgN,rfl⟩,
          by change t₀.1 (t₀.1.symm (g z))=y;rw[Equiv.apply_symm_apply,hgy]⟩)
    have hOge:3≤O.card:=by
      have:=(Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      rw[Finset.card_fin]at this;omega
    have hOlt:O.card<n:=by
      have hle:O.card≤n:=(Finset.card_le_univ O).trans (le_of_eq (Fintype.card_fin n))
      have hne:O.card≠n:=fun he=>by
        have hm:=cy N z;rw[hcardN,he]at hm
        have hev:Even (n*(Finset.univ.filter (fun h:Equiv.Perm (Fin n) =>
            h∈N∧h z=z)).card):=Even.mul_right ⟨n/2,by omega⟩ _
        rw[hm]at hev;exact(Nat.not_even_iff_odd.mpr hod_m) hev
      omega
    have hzO:z∈O:=Finset.mem_filter.mpr ⟨Finset.mem_univ z,1,N.one_mem,rfl⟩
    obtain⟨y,hy⟩:=Finset.card_pos.mp (by
      rw[Finset.card_erase_of_mem hzO];omega:0<(O.erase z).card)
    rcases Finset.mem_erase.mp hy with⟨hyz,hyO⟩
    rcases(Finset.mem_filter.mp hyO).2 with⟨h₀,hh₀,hh₀z⟩
    obtain⟨g,hgG,hgz,hgy⟩:=hgt.2 z y hyz.symm
    have hgN:g ∉ N:=fun h=>hyz.symm (cs (by rwa[hcardN]) h hgz hgy)
    have hg_inv:g⁻¹ ∉ N:=fun h=>hgN (by simpa only[inv_inv] using N.inv_mem h)
    obtain⟨w,_,hwO⟩:=Finset.exists_mem_notMem_of_card_lt_card
      (show O.card<(Finset.univ:Finset (Fin n)).card from by rw[Finset.card_fin];exact hOlt)
    obtain⟨u,huG,huz⟩:=hgt.1 z w
    by_cases huN:u∈N
    · exact hwO (Finset.mem_filter.mpr ⟨Finset.mem_univ w,u,huN,huz⟩)
    · have hgu:g⁻¹ * u∈N:=houtN _ (G.inv_mem hgG) u huG hg_inv huN
      let h₁ : Equiv.Perm (Fin n):=(g*(g⁻¹ * u)*g⁻¹)*h₀
      have hh₁ : h₁∈N:=N.mul_mem (hconjN g hgG _ hgu) hh₀
      have hh₁z:h₁ z=w:=by
        change g (g.symm (u (g.symm (h₀ z))))=w
        rw[hh₀z,←hgz,g.symm_apply_apply,g.apply_symm_apply,huz]
      exact hwO (Finset.mem_filter.mpr ⟨Finset.mem_univ w,h₁,hh₁,hh₁z⟩)
  refine⟨hno,fun⟨G,hmem⟩=>hno ⟨G,?_⟩⟩
  have h1:=(Finset.mem_filter.mp hmem).2
  have hcG:Nat.card G=k*n:=by rw[Nat.card_eq_fintype_card,Fintype.card_subtype];exact h1.1
  exact⟨hcG,(groupInduced_lambda_two_odd_rigidity_and_even_breakdown.1 n k (by omega)
    (Odd.pos hod) G hcG).mp hmem⟩
/-! ### Pillar V: Minimum Column-Pair Reflection Asymmetry, Phase Transition, and Cayley Gap -/
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem dc (n k : ℕ) (hn : 1 ≤ n) :
  ∃ A : Fin (k * n) → Fin n → Fin n, IsFreqRect n k A := by
 let _ : NeZero n:=⟨by omega⟩;let e:=bZ n
 let A:Fin (k*n)→Fin n→Fin n:=fun i j=>e ((i.1:ZMod n)+e.symm j)
 refine⟨A,fun i=>e.bijective.comp ((Equiv.addLeft _).bijective.comp e.symm.bijective),fun j p => ?_⟩
 let r:ZMod n:=e.symm p-e.symm j;have hr:r.val<n:=r.val_lt
 have hiff:∀i:Fin (k*n),A i j=p↔i.1 % n=r.val:=fun i=>by
  dsimp only[A];rw[←e.symm.injective.eq_iff,e.symm_apply_apply]
  exact⟨fun h=>by
    have hv:=congrArg ZMod.val (eq_sub_of_add_eq h)
    rwa[val_natCast]at hv,
   fun h=>(eq_add_of_sub_eq (val_injective n (by
    rw[val_natCast,h]))).symm⟩
 simp only[hiff]
 conv_rhs=>rw[←card_fin k]
 refine card_bij (fun i _ => (⟨i.1/n,by
   have hi:i.1<n*k:=mul_comm k n▸i.2;exact Nat.div_lt_of_lt_mul hi⟩:Fin k))
  (fun _ _ => mem_univ _)
  (fun Y l Z o he=>Fin.ext (by
   have m1:=(mem_filter.mp l).2;have m2:=(mem_filter.mp o).2;have d:Y.1/n=Z.1/n:=congrArg Fin.val he
   have e1:=Nat.div_add_mod Y.1 n;have e2:=Nat.div_add_mod Z.1 n
   rw[d,m1,←m2]at e1;exact e1.symm.trans e2))
  (fun t _ => ⟨⟨t.1*n+r.val,by
    calc t.1*n+r.val<t.1*n+n:=by omega
      _ = (t.1+1)*n:=by ring
      _ ≤ k*n:=Nat.mul_le_mul_right n (by omega)⟩,
   mem_filter.mpr ⟨mem_univ _,by
    rw[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]⟩,
   Fin.ext (by
    dsimp only
    rw[mul_comm t.1 n,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hr,add_zero])⟩)
private theorem ap {n k : ℕ} (hn : 1 ≤ n) :
  ∃ A : Fin (k * n) → Fin n → Fin n, IsFreqRect n k A ∧ ursDeviation A = minURSDeviation n k := by
 rcases dc n k hn with⟨A0,l⟩
 exact Nat.sInf_mem (s:={d:ℕ|∃A : Fin (k*n)→Fin n→Fin n,
   IsFreqRect n k A∧ursDeviation A=d}) ⟨ursDeviation A0,A0,l,rfl⟩
private theorem aT {n k : ℕ} {A : Fin (k * n) → Fin n → Fin n}
  (hA : IsFreqRect n k A) : minURSDeviation n k ≤ ursDeviation A :=
 Nat.sInf_le ⟨A, hA, rfl⟩
private theorem a9 {n k : ℕ} {A : Fin (k * n) → Fin n → Fin n}
  (hA : IsFreqRect n k A) : ursDeviation A = 0 ↔ IsURS n k A := by
 simp only[ursDeviation,Finset.sum_eq_zero_iff,mem_univ,mem_filter,true_and,
  forall_true_left,Int.natAbs_eq_zero,sub_eq_zero,Nat.cast_inj]
 refine⟨fun h=>⟨hA.1,hA.2,fun j1 j2 o p q => ?_⟩,
  fun h j1 j2 hj p q _ => h.2.2 j1 j2 (ne_of_lt hj) p q⟩
 have hsym:∀a b:Fin n,a<b→∀u v:Fin n,
   bivariateFreq A a b u v=bivariateFreq A a b v u:=fun a b l u v=>by
  rcases lt_trichotomy u v with huv|rfl|hvu
  · exact h a b l u v huv
  · rfl
  · exact(h a b l v u hvu).symm
 rcases lt_trichotomy j1 j2 with hj|rfl|hj
 · exact hsym j1 j2 hj p q
 · exact absurd rfl o
 · have hswap:∀u v,bivariateFreq A j1 j2 u v=bivariateFreq A j2 j1 v u:=fun u v=>by
     simp only[bivariateFreq,and_comm]
   rw[hswap,hswap];exact hsym j2 j1 hj q p
private theorem cX {m n : ℕ} (A : Fin m → Fin n → Fin n)
    (o : ∀ i, Bijective (A i)) {j1 j2 : Fin n} (Y : j1 ≠ j2) :
    (∑ p : Fin n, ∑ q ∈ univ.filter (fun s : Fin n => p < s),
      (bivariateFreq A j1 j2 p q + bivariateFreq A j1 j2 q p)) = m := by
  have hdiag:∀i:Fin m,A i j1≠A i j2:=fun i e=>Y ((o i).1 e)
  have h1:∀i:Fin m,(∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
        ((if A i j1=p∧A i j2=q then 1 else 0)+(if A i j1=q∧A i j2=p then 1 else 0)))=1:=fun i=>by
    set u:=A i j1;set v:=A i j2;have huv:u≠v:=hdiag i
    rcases lt_or_gt_of_ne huv with hlt|hgt
    · have he:∀p q:Fin n,p<q→((if u=p∧v=q then 1 else 0)+(if u=q∧v=p then 1 else 0)) =
          (if p=u then if q=v then 1 else 0 else 0):=fun p q l=>by
        rw[if_neg (fun h:u=q∧v=p=>not_lt_of_gt hlt (by rw[h.1,h.2];exact l)),add_zero,←ite_and]
        exact if_congr ⟨fun h=>⟨h.1.symm,h.2.symm⟩,fun h=>⟨h.1.symm,h.2.symm⟩⟩ rfl rfl
      rw[sum_congr rfl (fun p _ => sum_congr rfl fun q hq=>he p q (mem_filter.mp hq).2)]
      simp only[Finset.sum_ite_irrel,sum_const_zero,sum_ite_eq',
        mem_univ,mem_filter,hlt,and_self,↓reduceIte]
    · have he:∀p q:Fin n,p<q→((if u=p∧v=q then 1 else 0)+(if u=q∧v=p then 1 else 0)) =
          (if p=v then if q=u then 1 else 0 else 0):=fun p q l=>by
        rw[if_neg (fun h:u=p∧v=q=>not_lt_of_gt hgt (by rw[h.1,h.2];exact l)),zero_add,←ite_and]
        exact if_congr ⟨fun h=>⟨h.2.symm,h.1.symm⟩,fun h=>⟨h.2.symm,h.1.symm⟩⟩ rfl rfl
      rw[sum_congr rfl (fun p _ => sum_congr rfl fun q hq=>he p q (mem_filter.mp hq).2)]
      simp only[Finset.sum_ite_irrel,sum_const_zero,sum_ite_eq',
        mem_univ,mem_filter,hgt,and_self,↓reduceIte]
  have hexch:(∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
      (bivariateFreq A j1 j2 p q+bivariateFreq A j1 j2 q p)) =
      ∑i:Fin m,∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),((if A i j1=p∧A i j2=q then 1 else 0) +
          (if A i j1=q∧A i j2=p then 1 else 0)):=by
    simp only[bivariateFreq,card_filter,←sum_add_distrib]
    rw[sum_comm];refine sum_congr rfl fun p _ => sum_comm
  rw[hexch,sum_congr rfl (fun i _ => h1 i),sum_const,smul_eq_mul,card_fin,mul_one]
private theorem bh (n : ℕ) :
  (∑ j1 : Fin n, (univ.filter (fun j : Fin n => j1 < j)).card) = n.choose 2 := by
 induction n with
 | zero=>rfl
 | succ n ih =>
  rw[Fin.sum_univ_castSucc,Nat.choose_succ_succ,Nat.choose_one_right]
  have hlast:(univ.filter (fun j:Fin (n+1)=>Fin.last n<j)).card=0 :=
   card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h=>by
    have:=j.2;change n<j.1 at h;omega)
  have hstep:∀i:Fin n,(univ.filter (fun j:Fin (n+1)=>i.castSucc<j)).card =
     (univ.filter (fun j:Fin n=>i<j)).card+1:=fun i=>by
   have hins:univ.filter (fun j:Fin (n+1)=>i.castSucc<j) =
     insert (Fin.last n) ((univ.filter (fun j:Fin n=>i<j)).map
      ⟨Fin.castSucc,Fin.castSucc_injective n⟩):=by
    ext j;simp only[mem_filter,mem_univ,true_and,mem_insert,Finset.mem_map,Embedding.coeFn_mk]
    refine Fin.lastCases (by simp only[true_or,iff_true];exact i.2)
      (fun u=>⟨fun h=>Or.inr ⟨u,h,rfl⟩,
        fun h=>h.elim (fun e=>absurd (congrArg Fin.val e) (ne_of_lt u.2))
          fun⟨v,hv,ev⟩=>Fin.castSucc_injective n ev▸hv⟩) j
   rw[hins,card_insert_of_notMem (fun h=>by
    rcases Finset.mem_map.mp h with⟨u,_,e⟩
    exact absurd (congrArg Fin.val e) (ne_of_lt u.2)),card_map]
  rw[hlast,add_zero,sum_congr rfl (fun i _ => hstep i),sum_add_distrib,ih,
   sum_const,smul_eq_mul,card_fin,mul_one,add_comm]
private theorem cm {m n : ℕ} (A : Fin m → Fin n → Fin n) (l : ∀ i, Bijective (A i)) :
    ursDeviation A % 2 = (n.choose 2 * m) % 2 := by
  have habs_mod:∀a b:ℕ,Int.natAbs ((a:ℤ)-(b:ℤ)) % 2=(a+b) % 2:=fun a b=>by
    by_cases h:b≤a
    · have : Int.natAbs ((a:ℤ)-(b:ℤ))=a-b:=by
        rw[←Int.ofNat_sub h];exact Int.natAbs_natCast (a-b)
      rw[this];omega
    · have : Int.natAbs ((a:ℤ)-(b:ℤ))=b-a:=by
        rw[←Int.natAbs_neg,neg_sub,←Int.ofNat_sub (by omega)];exact Int.natAbs_natCast _
      rw[this];omega
  have hpair:∀j1 j2:Fin n,j1<j2→(∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
        Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ))) % 2 =
      m % 2:=fun j1 j2 hj=>by
    rw[sum_nat_mod,sum_congr rfl (fun p _=>by
        rw[sum_nat_mod,sum_congr rfl (fun q _ => habs_mod _ _),←sum_nat_mod]),
      ←sum_nat_mod,cX A l (ne_of_lt hj)]
  dsimp only[ursDeviation]
  rw[sum_nat_mod,sum_congr rfl (fun j1 _=>by
      rw[sum_nat_mod,sum_congr rfl (fun j2 hj =>
        hpair j1 j2 (mem_filter.mp hj).2),←sum_nat_mod]),←sum_nat_mod]
  simp only[sum_const,smul_eq_mul,←sum_mul,bh]
private theorem bn {n k₁ k₂ : ℕ} (hn : 1 ≤ n) :
  minURSDeviation n (k₁ + k₂) ≤ minURSDeviation n k₁ + minURSDeviation n k₂ := by
 rcases ap (k:=k₁) hn with⟨l,e6,Z⟩
 rcases ap (k:=k₂) hn with⟨A2,d9,q0⟩
 let S:=aw l A2
 have hbiv:∀j1 j2 p q,bivariateFreq S j1 j2 p q =
  bivariateFreq l j1 j2 p q+bivariateFreq A2 j1 j2 p q:=bO l A2
 have hS:IsFreqRect n (k₁ + k₂) S:=⟨fun i=>by
   by_cases h:i.1<k₁ * n
   · have he:S i=l ⟨i.1,h⟩:=funext fun _ => dif_pos h
     rw[he];exact e6.1 ⟨i.1,h⟩
   · have he:S i=A2 ⟨i.1-k₁ * n,by
       have hi2:i.1<k₁ * n+k₂ * n:=by rw[←add_mul];exact i.2
       omega⟩ :=
       funext fun _ => dif_neg h
     rw[he];exact d9.1 _,
  fun j p=>by
   have hc:∀{m} (B:Fin m→Fin n→Fin n),(univ.filter (fun i=>B i j=p)).card=bivariateFreq B j j p p :=
    fun _=>by simp only[bivariateFreq,and_self]
   rw[hc,hbiv,←hc,←hc,e6.2 j p,d9.2 j p]⟩
 have hdev:ursDeviation S≤ursDeviation l+ursDeviation A2:=by
  dsimp only[ursDeviation];simp only[←sum_add_distrib]
  refine sum_le_sum fun j1 _ => sum_le_sum fun j2 _ =>
   sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  rw[hbiv,hbiv];set a₁ := (bivariateFreq l j1 j2 p q:ℤ);set o:=(bivariateFreq l j1 j2 q p:ℤ)
  set a₂ := (bivariateFreq A2 j1 j2 p q:ℤ);set Y:=(bivariateFreq A2 j1 j2 q p:ℤ)
  have he:((bivariateFreq l j1 j2 p q+bivariateFreq l j1 j2 p q):ℕ) =
   bivariateFreq l j1 j2 p q+bivariateFreq l j1 j2 p q:=rfl
  have _ := he;rw[Nat.cast_add,Nat.cast_add,show(a₁ + a₂)-(o+Y)=(a₁ - o)+(a₂ - Y)from by ring]
  exact Int.natAbs_add_le _ _
 rw[←Z,←q0];exact(aT hS).trans hdev
end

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
  have hz_iff:∀n k:ℕ,1≤n→1≤k→(minURSDeviation n k=0↔n=1∨Even k∨(Even n∧minOddURS n≤k)):=by
    intro n k hn hk
    have h0:minURSDeviation n k=0↔∃A,IsURS n k A:=by
      rcases ap (k:=k) hn with⟨A,hA,he⟩
      exact⟨fun hz=>⟨A,(a9 hA).mp (he.trans hz)⟩,fun⟨B,hB⟩=>Nat.eq_zero_of_le_zero
          ((aT ⟨hB.1,hB.2.1⟩).trans (le_of_eq ((a9 ⟨hB.1,hB.2.1⟩).mpr hB)))⟩
    rw[h0]
    by_cases hn1:n=1
    · subst hn1;simp only[true_or,iff_true]
      rcases dc 1 k le_rfl with⟨A,hA⟩
      exact⟨A,hA.1,hA.2,fun j₁ j₂ h=>absurd (Subsingleton.elim j₁ j₂) h⟩
    · simp only[hn1,false_or]
      have hn2:2≤n:=by omega
      rcases Nat.even_or_odd k with hek|hok
      · simp only[hek,true_or,iff_true]
        exact isURS_characterization_and_operations.2.2.2.2.2.2.2 n k (by omega) hek
      · simp only[Nat.not_even_iff_odd.mpr hok,false_or]
        rcases Nat.even_or_odd n with hen|hon
        · simp only[hen,true_and]
          exact(aC hn2 hen).2.2.2.2 k hok
        · simp only[Nat.not_even_iff_odd.mpr hon,false_and,iff_false]
          have hn3:3≤n:=by rcases hon with⟨t,rfl⟩;omega
          exact isURS_characterization_and_operations.2.2.1 n k hn3 hon hok
  have h2:∀n:ℕ,1≤n→minURSDeviation n 2=0:=fun n hn =>
    (hz_iff n 2 hn (by omega)).mpr (Or.inr (Or.inl even_two))
  refine⟨fun n k hn _ => ap hn,fun n k A hA=>⟨a9 hA,cm A hA.1⟩,fun n k₁ k₂ hn=>bn hn,
    fun n k hn=>(bn hn).trans (by rw[h2 n hn,add_zero]),
    hz_iff,fun n k hn hen hok hlt => ?_⟩
  rcases ap (n:=n) (k:=k) (by omega)with⟨A,hA,he⟩
  have hmod:=cm A hA.1
  have hev:Even (minURSDeviation n k):=by
    rw[←he];rcases hen with⟨t,rfl⟩
    have : (k*(t+t)) % 2=0:=by rw[show k*(t+t)=2*(k*t)from by ring];omega
    rw[Nat.mul_mod,this,mul_zero]at hmod
    exact⟨ursDeviation A/2,by omega⟩
  have hne0:minURSDeviation n k≠0:=fun hz=>by
    rcases(hz_iff n k (by omega) (Odd.pos hok)).mp hz with h1|hek|⟨_,hle⟩
    · omega
    · exact(Nat.not_even_iff_odd.mpr hok) hek
    · omega
  exact⟨by rcases hev with⟨u,hu⟩;omega,hev⟩
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem cY {n k : ℕ} (_hn : 3 ≤ n) (o : Odd n) (Y : Odd k)
  {A : Fin (k * n) → Fin n → Fin n} (hA : IsFreqRect n k A) :
  3 * n.choose 2 ≤ ursDeviation A := by
 have hpair:∀j1 j2:Fin n,j1<j2→3≤∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
    Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ)):=by
  intro j1 j2 hj
  let D:Fin n→Fin n→ℤ:=fun p q=>(bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ)
  let S:ℕ:=∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),Int.natAbs (D p q)
  have hSodd:S % 2=1:=by
   have habs:∀a b:ℕ,Int.natAbs ((a:ℤ)-(b:ℤ)) % 2=(a+b) % 2:=fun a b=>by
    by_cases h:b≤a
    · rw[←Int.ofNat_sub h,Int.natAbs_natCast];omega
    · rw[←Int.natAbs_neg,neg_sub,←Int.ofNat_sub (by omega),Int.natAbs_natCast];omega
   rw[sum_nat_mod,sum_congr rfl (fun p _=>by
     rw[sum_nat_mod,sum_congr rfl (fun q _ => habs _ _),←sum_nat_mod]),
    ←sum_nat_mod,cX A hA.1 (ne_of_lt hj)]
   rcases Odd.mul Y o with⟨t,ht⟩;omega
  have hrow0:∀p:Fin n,(∑q:Fin n,D p q)=0:=fun p=>by
   dsimp only[D];rw[sum_sub_distrib,sub_eq_zero]
   have h1:(∑q:Fin n,bivariateFreq A j1 j2 p q)=(univ.filter (fun i=>A i j1=p)).card:=by
    simp only[bivariateFreq,card_filter];rw[sum_comm];refine sum_congr rfl fun i _ => ?_
    by_cases hp:A i j1=p
    · simp only[hp,true_and,sum_ite_eq,mem_univ,↓reduceIte]
    · simp only[hp,false_and,↓reduceIte,sum_const_zero]
   have h2:(∑q:Fin n,bivariateFreq A j1 j2 q p)=(univ.filter (fun i=>A i j2=p)).card:=by
    simp only[bivariateFreq,card_filter];rw[sum_comm];refine sum_congr rfl fun i _ => ?_
    by_cases hp:A i j2=p
    · simp only[hp,and_true,sum_ite_eq,mem_univ,↓reduceIte]
    · simp only[hp,and_false,↓reduceIte,sum_const_zero]
   rw[hA.2 j1 p]at h1;rw[hA.2 j2 p]at h2;exact_mod_cast h1.trans h2.symm
  by_contra hlt
  have hS1:S=1:=by change ¬3≤S at hlt;omega
  let P:Finset (Fin n×Fin n):=univ.filter (fun x=>x.1<x.2)
  have hPS:(∑x∈P,Int.natAbs (D x.1 x.2))=1:=by
   rw[←hS1];dsimp only[S,P];rw[sum_filter,Fintype.sum_prod_type]
   exact sum_congr rfl fun p _ => (sum_filter _ _).symm
  have hex:∃l∈P,Int.natAbs (D l.1 l.2)≠0:=by
   by_contra hall;push Not at hall
   rw[sum_eq_zero hall]at hPS;omega
  rcases hex with⟨⟨p0,q0⟩,hp0,hnz⟩
  have hle1:∀x∈P,x≠(p0,q0)→D x.1 x.2=0:=fun x hx Z=>by
   have hadd:=add_sum_erase P (fun y=>Int.natAbs (D y.1 y.2)) hp0;rw[hPS]at hadd
   have hle:=single_le_sum (f:=fun y:Fin n×Fin n=>Int.natAbs (D y.1 y.2))
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Z,hx⟩)
   exact Int.natAbs_eq_zero.mp (by omega)
  have hall_q:∀q:Fin n,q≠q0→D p0 q=0:=fun q hq=>by
   rcases lt_trichotomy p0 q with h1|rfl|h1
   · exact hle1 (p0,q) (mem_filter.mpr ⟨mem_univ _,h1⟩)
      (fun e=>hq (Prod.mk.inj e).2)
   · exact sub_self _
   · have hqp:D q p0=0:=hle1 (q,p0) (mem_filter.mpr ⟨mem_univ _,h1⟩)
       (fun e=>not_lt_of_gt h1 (by
        have hlt0:p0<q0:=(mem_filter.mp hp0).2;have eq0:p0=q0:=(Prod.mk.inj e).2
        rw[eq0]at hlt0;exact absurd hlt0 (lt_irrefl _)))
     dsimp only[D]at hqp ⊢;linarith only[hqp]
  have hr:=hrow0 p0
  rw[←add_sum_erase _ _ (mem_univ q0),
   sum_eq_zero (fun q hq=>hall_q q (mem_erase.mp hq).1),add_zero]at hr
  exact hnz (by rw[hr];rfl)
 calc 3*n.choose 2
     = ∑j1:Fin n,∑_j₂∈univ.filter (fun j:Fin n=>j1<j),3:=by
       simp only[sum_const,smul_eq_mul,←sum_mul,bh,mul_comm]
   _ ≤ ursDeviation A:=sum_le_sum fun j1 _ => sum_le_sum fun j2 hj=>hpair j1 j2 (mem_filter.mp hj).2
private theorem a7 {n : ℕ} (_hn : 1 ≤ n)
    {A : Fin n → Fin n → Fin n} (hA : IsFreqRect n (1 : ℕ) (fun i : Fin (1 * n) =>
      A ⟨i.1, by omega⟩)) :
    ursDeviation A + 2 * intercalateCount A = n * n.choose 2 := by
  have hle1:∀j1 j2 p q:Fin n,bivariateFreq A j1 j2 p q≤1:=fun j1 j2 p q=>by
    calc bivariateFreq A j1 j2 p q
        ≤ (univ.filter (fun i:Fin (1*n)=>A ⟨i.1,by omega⟩ j1=p)).card :=
          card_le_card_of_injOn (fun i=>(⟨i.1,by omega⟩:Fin (1*n)))
            (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
            (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
      _ = 1:=hA.2 j1 p
  have habs:∀a b:ℕ,a≤1→b≤1→Int.natAbs ((a:ℤ)-(b:ℤ))+2*(a*b)=a+b:=fun a b ha hb=>by
    rcases(by omega:a=0∨a=1)with rfl|rfl <;>
      rcases(by omega:b=0∨b=1)with rfl|rfl<;>rfl
  have hint_pair:∀j1 j2:Fin n,j1<j2→(∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
        bivariateFreq A j1 j2 p q*bivariateFreq A j1 j2 q p) =
      (univ.filter (fun r:Fin n×Fin n =>
        r.1<r.2∧A r.1 j1≠A r.1 j2∧A r.1 j1=A r.2 j2∧A r.1 j2=A r.2 j1)).card:=by
    intro j1 j2 hj
    let R:=univ.filter (fun r:Fin n×Fin n =>
      r.1<r.2∧A r.1 j1≠A r.1 j2∧A r.1 j1=A r.2 j2∧A r.1 j2=A r.2 j1)
    let T:=(univ.filter (fun pq:Fin n×Fin n=>pq.1<pq.2)).sigma (fun pq =>
      (univ.filter (fun i=>A i j1=pq.1∧A i j2=pq.2)) ×ˢ
        (univ.filter (fun i=>A i j1=pq.2∧A i j2=pq.1)))
    have hTc:T.card=∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
        bivariateFreq A j1 j2 p q*bivariateFreq A j1 j2 q p:=by
      simp only[T,card_sigma,card_product,bivariateFreq];rw[sum_filter,Fintype.sum_prod_type]
      exact sum_congr rfl fun p _ => (sum_filter _ _).symm
    rw[←hTc]
    refine card_bij (fun⟨_,q0,q4⟩ _=>if q0<q4 then(q0,q4)else(q4,q0)) (fun⟨⟨p,q⟩,q0,q4⟩ ht=>by
        rcases mem_sigma.mp ht with⟨e7,e6⟩
        have hlt:p<q:=(mem_filter.mp e7).2
        rcases(mem_filter.mp (mem_product.mp e6).1).2 with⟨a1,a2⟩
        rcases(mem_filter.mp (mem_product.mp e6).2).2 with⟨b1,b2⟩
        have d9:q0≠q4:=fun e=>ne_of_lt hlt (a1.symm.trans (e▸b1));dsimp only;by_cases h:q0<q4
        · rw[if_pos h];exact mem_filter.mpr ⟨mem_univ _,h,
            by rw[a1,a2];exact ne_of_lt hlt,a1.trans b2.symm,a2.trans b1.symm⟩
        · have h':q4<q0:=lt_of_le_of_ne (le_of_not_gt h) d9.symm
          rw[if_neg h];exact mem_filter.mpr ⟨mem_univ _,h',
            by rw[b1,b2];exact ne_of_gt hlt,b1.trans a2.symm,b2.trans a1.symm⟩)
      (fun⟨⟨q5,q7⟩,a₁,l⟩ Y ⟨⟨q6,q8⟩,a₂,o⟩ Z he=>by
        rcases mem_sigma.mp Y with⟨e9,pr1⟩
        rcases mem_sigma.mp Z with⟨e8,pr2⟩
        have lt1:=(mem_filter.mp e9).2;have lt2:=(mem_filter.mp e8).2
        rcases(mem_filter.mp (mem_product.mp pr1).1).2 with⟨u1,u2⟩
        rcases(mem_filter.mp (mem_product.mp pr1).2).2 with⟨v1,_⟩
        rcases(mem_filter.mp (mem_product.mp pr2).1).2 with⟨w1,w2⟩
        rcases(mem_filter.mp (mem_product.mp pr2).2).2 with⟨z1,_⟩
        dsimp only at he
        by_cases c1:a₁ < l<;>by_cases c2:a₂ < o<;>simp only[c1,c2,↓reduceIte,Prod.mk.injEq]at he
        · rcases he with⟨rfl,rfl⟩
          have ep:q5=q6:=u1.symm.trans w1;have eq:q7=q8:=u2.symm.trans w2;subst ep eq;rfl
        · rcases he with⟨rfl,rfl⟩
          exact absurd (lt_trans lt1 (by rw[←v1,w1,←u1,z1];exact lt2)) (lt_irrefl _)
        · rcases he with⟨rfl,rfl⟩
          exact absurd (lt_trans lt1 (by rw[←u1,z1,←v1,w1];exact lt2)) (lt_irrefl _)
        · rcases he with⟨rfl,rfl⟩
          have ep:q5=q6:=u1.symm.trans w1;have eq:q7=q8:=u2.symm.trans w2
          subst ep eq;rfl)
      (fun⟨q0,q4⟩ hr=>by
        rcases(mem_filter.mp hr).2 with⟨hi,d9,e1,e2⟩
        rcases lt_or_gt_of_ne d9 with hlt|hgt
        · exact⟨⟨(A q0 j1,A q0 j2),(q0,q4)⟩,mem_sigma.mpr
            ⟨mem_filter.mpr ⟨mem_univ _,hlt⟩,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,
               mem_filter.mpr ⟨mem_univ _,e2.symm,e1.symm⟩⟩⟩,if_pos hi⟩
        · exact⟨⟨(A q0 j2,A q0 j1),(q4,q0)⟩,mem_sigma.mpr
            ⟨mem_filter.mpr ⟨mem_univ _,hgt⟩,mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_univ _,e2.symm,e1.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩⟩,
            if_neg (not_lt_of_gt hi)⟩)
  have hint_tot:intercalateCount A=∑j1:Fin n,∑j2∈univ.filter (fun j:Fin n=>j1<j),
        (univ.filter (fun r:Fin n×Fin n =>
          r.1<r.2∧A r.1 j1≠A r.1 j2∧A r.1 j1=A r.2 j2∧A r.1 j2=A r.2 j1)).card:=by
    simp only[intercalateCount,card_filter]
    conv_lhs=>rw[Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type]
    refine sum_congr rfl fun j1 _ => ?_
    rw[sum_filter];refine sum_congr rfl fun j2 _ => ?_
    by_cases hj:j1<j2
    · simp only[hj,↓reduceIte,true_and]
    · rw[if_neg hj];exact sum_eq_zero fun r _ => if_neg fun h=>hj h.2.1
  have hbij:∀i:Fin n,Bijective (A i):=fun i=>hA.1 ⟨i.1,by omega⟩
  rw[hint_tot];dsimp only[ursDeviation];rw[mul_sum,←sum_add_distrib]
  calc (∑j1:Fin n,((∑j2∈univ.filter (fun j=>j1<j),∑p:Fin n,∑q∈univ.filter (fun s=>p<s),
            Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ))) +
        2*∑j2∈univ.filter (fun j=>j1<j),(univ.filter (fun r:Fin n×Fin n =>
            r.1<r.2∧A r.1 j1≠A r.1 j2∧A r.1 j1=A r.2 j2∧A r.1 j2=A r.2 j1)).card))
      = ∑j1:Fin n,∑_j₂∈univ.filter (fun j=>j1<j),n:=sum_congr rfl fun j1 _=>by
          rw[mul_sum,←sum_add_distrib];refine sum_congr rfl fun j2 hj => ?_
          rw[←hint_pair j1 j2 (mem_filter.mp hj).2];simp only[mul_sum,←sum_add_distrib]
          rw[sum_congr rfl (fun p _ => sum_congr rfl fun q _ =>
            habs _ _ (hle1 _ _ _ _) (hle1 _ _ _ _)),cX A hbij (ne_of_lt (mem_filter.mp hj).2)]
    _ = n*n.choose 2:=by simp only[sum_const,smul_eq_mul,←sum_mul,bh];exact mul_comm _ _
private def au {n : ℕ} (l : Perm (Fin n)) : ℕ :=
 (univ.filter (fun x : Fin n × Fin n => x.1 < x.2 ∧ l x.1 = x.2 ∧ l x.2 = x.1)).card
private theorem aE {n : ℕ} (Y : Perm (Fin n)) (Z : ∀ x : Fin n, Y x ≠ x) : 2 * au Y ≤ n ∧
  (n % 4 = 1 → 5 ≤ n → 2 * au Y ≤ (if Perm.sign Y = 1 then n - 5 else n - 3)) ∧
  (n % 4 = 2 → 6 ≤ n → Perm.sign Y = 1 → 2 * au Y ≤ n - 4) := by
 let S:Finset (Fin n):=univ.filter (fun x=>Y (Y x)=x)
 let R:Finset (Fin n):=univ.filter (fun x=>¬Y (Y x)=x)
 have hSR:S.card+R.card=n:=(card_filter_add_card_filter_not (s:=univ)
  (fun x:Fin n=>Y (Y x)=x)).trans (card_fin n)
 have hSc:S.card=2*au Y:=by
  let P:=univ.filter (fun x:Fin n×Fin n=>x.1<x.2∧Y x.1=x.2∧Y x.2=x.1);change S.card=2*P.card
  have hbij:S.card=(P ×ˢ (univ:Finset Bool)).card:=card_bij
   (fun x hx=>if x<Y x then((x,Y x),false)else((Y x,x),true))
   (fun x hx=>by
    have hxx:=(mem_filter.mp hx).2
    rcases lt_or_gt_of_ne (Z x).symm with h|h
    · rw[if_pos h];exact mem_product.mpr
       ⟨mem_filter.mpr ⟨mem_univ _,h,rfl,hxx⟩,mem_univ _⟩
    · rw[if_neg (not_lt_of_gt h)];exact mem_product.mpr
       ⟨mem_filter.mpr ⟨mem_univ _,h,hxx,rfl⟩,mem_univ _⟩)
   (fun l _ o _ he=>by
    by_cases c1:l<Y l<;>by_cases c2:o<Y o <;>
     simp only[c1,c2,↓reduceIte,Prod.mk.injEq,reduceCtorEq,and_false]at he
    · exact he.1.1
    · exact he.1.2)
   (fun⟨⟨a,b⟩,fl⟩ hp=>by
    rcases(mem_filter.mp (mem_product.mp hp).1).2 with⟨e7,ea,eb⟩
    cases fl
    · exact⟨a,mem_filter.mpr ⟨mem_univ a,by rw[ea,eb]⟩,
       by rw[ea,if_pos e7]⟩
    · exact⟨b,mem_filter.mpr ⟨mem_univ b,by rw[eb,ea]⟩,
       by rw[eb,if_neg (not_lt_of_gt e7)]⟩)
  rw[hbij,card_product,card_univ,Fintype.card_bool,mul_comm]
 have hR_map:∀x∈R,Y x∈R:=fun x hx=>mem_filter.mpr ⟨mem_univ _,
  fun e=>(mem_filter.mp hx).2 (Y.injective e)⟩
 have hR_ge3:R.card=0∨3≤R.card:=by
  by_cases h0:R.card=0
  · exact Or.inl h0
  · right
    by_contra hlt
    rcases(by omega:R.card=1∨R.card=2)with h1|h2
    · rcases card_eq_one.mp h1 with⟨u,hu⟩
      have huR:u∈R:=hu▸mem_singleton_self u;exact Z u (mem_singleton.mp (hu▸hR_map u huR))
    · rcases card_eq_two.mp h2 with⟨u,v,e6,hu⟩
      have huR:u∈R:=hu▸mem_insert_self u {v}
      have hvR:v∈R:=hu▸mem_insert_of_mem (mem_singleton_self v)
      have htu:Y u=v:=by
       have m:=hR_map u huR;rw[hu,mem_insert,mem_singleton]at m;exact m.resolve_left (Z u)
      have htv:Y v=u:=by
       have m:=hR_map v hvR;rw[hu,mem_insert,mem_singleton]at m;exact m.resolve_right (Z v)
      exact(mem_filter.mp huR).2 (by rw[htu,htv])
 refine⟨by omega,fun ef e9 => ?_,fun ee e8 d9 => ?_⟩
 · have hne0:R.card≠0:=by omega
   have hr3:3≤R.card:=hR_ge3.resolve_left hne0
   split_ifs with d9
   · have hne3:R.card≠3:=fun h3=>by
       obtain⟨u,hu⟩:=card_pos.mp (by omega:0<R.card)
       let v:=Y u;let w:=Y v;have hv:v∈R:=hR_map u hu;have hw:w∈R:=hR_map v hv
       have e6:u≠v:=(Z u).symm;have hvw:v≠w:=(Z v).symm
       have huw:u≠w:=fun e=>(mem_filter.mp hu).2 e.symm
       have hReq:R={u,v,w}:=(eq_of_subset_of_card_le (fun x hx=>by
         simp only[mem_insert,mem_singleton]at hx
         rcases hx with rfl|rfl|rfl<;>assumption)
        (by rw[h3,card_insert_of_notMem (by simp[e6,huw]),Finset.card_pair hvw])).symm
       have htw:Y w=u:=by
        have m:=hR_map w hw;rw[hReq,mem_insert,mem_insert,mem_singleton]at m
        rcases m with e|e|e
        · exact e
        · exact absurd (Y.injective e) huw.symm
        · exact absurd e (Z w)
       let α : Perm (Fin n):=swap v w*swap u v*Y
       have hα_val:∀x:Fin n,α x = if x∈R then x else Y x:=fun x=>by
        by_cases hxR:x∈R
        · rw[if_pos hxR];rw[hReq]at hxR
          simp only[mem_insert,mem_singleton]at hxR
          rcases hxR with hx'|hx'|hx'
          · rw[hx'];change(swap v w) ((swap u v) v)=u
            rw[swap_apply_right,swap_apply_of_ne_of_ne e6 huw]
          · rw[hx'];change(swap v w) ((swap u v) w)=v
            rw[swap_apply_of_ne_of_ne huw.symm hvw.symm,swap_apply_right]
          · rw[hx'];change(swap v w) ((swap u v) (Y w))=w;rw[htw,swap_apply_left,swap_apply_left]
        · rw[if_neg hxR]
          have htx:Y x ∉ R:=fun h=>hxR (mem_filter.mpr ⟨mem_univ x,
           fun e=>(mem_filter.mp h).2 (by rw[e])⟩)
          have hne3':Y x≠u∧Y x≠v∧Y x≠w:=⟨fun e=>htx (e▸hu),fun e=>htx (e▸hv),fun e=>htx (e▸hw)⟩
          change(swap v w) ((swap u v) (Y x))=Y x
          rw[swap_apply_of_ne_of_ne hne3'.1 hne3'.2.1,swap_apply_of_ne_of_ne hne3'.2.1 hne3'.2.2]
       have hα_s:Perm.sign α = 1:=by
        simp only[α,map_mul,Perm.sign_swap hvw,Perm.sign_swap e6,d9];norm_num
       have hS_alpha:∀x∈S,α x∈S ∧ α x≠x ∧ α (α x)=x:=fun x hx=>by
        have hxR:x ∉ R:=fun h=>(mem_filter.mp h).2 (mem_filter.mp hx).2
        have hxx:=(mem_filter.mp hx).2;have htxS:Y x∈S:=mem_filter.mpr ⟨mem_univ _,by rw[hxx]⟩
        have htxR:Y x ∉ R:=fun h=>(mem_filter.mp h).2 (by rw[hxx]);rw[hα_val x,if_neg hxR]
        exact⟨htxS,Z x,by rw[hα_val (Y x),if_neg htxR,hxx]⟩
       have hgen:=c4 (α := Fin n);have htc_odd:Odd (au Y):=⟨(n-5)/4,by omega⟩
       have hs2:Perm.sign α = -1:=by
        rw[hgen (au Y) S α hSc hS_alpha (fun x hx=>by
         rw[hα_val,if_pos (mem_filter.mpr ⟨mem_univ x,fun e=>hx (mem_filter.mpr ⟨mem_univ x,e⟩)⟩)])]
        exact Odd.neg_one_pow htc_odd
       rw[hα_s]at hs2;cases hs2
     have hne4:R.card≠4:=by omega
     omega
   · omega
 · rcases hR_ge3 with h0|h3
   · exfalso
     have hfpf:∀x:Fin n,Y x≠x∧Y (Y x)=x:=fun x=>⟨Z x,by
      by_contra hn;have : x∈R:=mem_filter.mpr ⟨mem_univ x,hn⟩
      have:=card_pos.mpr ⟨x,this⟩;omega⟩
     have hs2:=cr Y hfpf (m:=n/2) (by rw[Fintype.card_fin];omega) ⟨(n/2)/2,by omega⟩
     rw[d9]at hs2;cases hs2
   · omega
private theorem bi {n : ℕ} (hn : 3 ≤ n) {A : Fin (1 * n) → Fin n → Fin n} (hA : IsFreqRect n 1 A) :
  (n % 4 = 1 → 5 ≤ n → 3 * n.choose 2 + (n - 1) ^ 2 / 2 ≤ ursDeviation A) ∧
  (n % 4 = 2 → 6 ≤ n → n * (n - 2) ≤ ursDeviation A) ∧
  (n = 5 → 42 ≤ ursDeviation A) := by
 let A0:Fin n→Fin n→Fin n:=fun i j=>A ⟨i.1,by omega⟩ j
 have hdev_eq:ursDeviation A=ursDeviation A0:=by
  have hb:∀j1 j2 p q,bivariateFreq A j1 j2 p q=bivariateFreq A0 j1 j2 p q :=
   fun j1 j2 p q=>card_bij (fun i _ => (⟨i.1,by omega⟩:Fin n))
    (fun i hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
    (fun i hi=>⟨⟨i.1,by omega⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)
  simp only[ursDeviation,hb]
 have hdual:=a7 (by omega) (A:=A0) hA
 have hsym_bij:∀p:Fin n,∃ (fP : Perm (Fin n)),∀j,A0 (fP j) j=p:=fun p=>by
  have hex:∀j:Fin n,∃i : Fin n,A0 i j=p:=fun j=>by
   obtain⟨i,hi⟩:=card_pos.mp (by rw[hA.2 j p];omega)
   exact⟨⟨i.1,by omega⟩,(mem_filter.mp hi).2⟩
  choose f hf using hex
  have hinj:Injective f:=fun j1 j2 he =>
   (hA.1 ⟨(f j1).1,by omega⟩).1 ((hf j1).trans (he▸(hf j2).symm))
  exact⟨ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩),hf⟩
 choose fP q0 using hsym_bij
 have hfP_uniq:∀p j i,A0 i j=p ↔ fP p j=i:=fun p j i=>⟨fun h=>by
   rcases card_eq_one.mp (hA.2 j p)with⟨w,hw⟩
   have m1:(⟨i.1,by omega⟩:Fin (1*n))∈({w}:Finset _):=hw▸mem_filter.mpr ⟨mem_univ _,h⟩
   have m2:(⟨(fP p j).1,by omega⟩:Fin (1*n))∈({w}:Finset _) := hw▸mem_filter.mpr ⟨mem_univ _,q0 p j⟩
   exact Fin.ext (by
    simpa only using congrArg Fin.val
     ((mem_singleton.mp m2).trans (mem_singleton.mp m1).symm)),
  fun h=>h▸q0 p j⟩
 let τ : Fin n→Fin n→Perm (Fin n):=fun p q=>(fP p)⁻¹ * fP q
 have hder:∀p q:Fin n,p≠q→∀j,τ p q j≠j:=fun p q d9 j e=>by
  have : fP q j = fP p j:=(fP p).symm.injective
   ((show(fP p).symm (fP q j)=j from e).trans ((fP p).symm_apply_apply j).symm)
  exact d9 ((q0 p j).symm.trans (this▸q0 q j))
 let UP:Finset (Fin n×Fin n):=univ.filter (fun x=>x.1<x.2)
 have hUPc:UP.card=n.choose 2:=by rw[←bh n,card_filter,Fintype.sum_prod_type];simp only[card_filter]
 have hint_sum:2*intercalateCount A0=∑pq∈UP,2*au (τ pq.1 pq.2):=by
  rw[←mul_sum];refine congrArg (2 * ·) ?_
  dsimp only[au];rw[←card_sigma]
  refine card_bij (fun q _ =>
    let p1:=A0 q.1.1 q.2.1;let p2:=A0 q.1.1 q.2.2
    if p1<p2 then⟨(p1,p2),q.2⟩ else⟨(p2,p1),q.2⟩)
   (fun⟨⟨q6,q7⟩,⟨j1,j2⟩⟩ hq=>by
    rcases(mem_filter.mp hq).2 with⟨_,hj,e8,e1,e2⟩
    have a1:=(hfP_uniq _ j1 q6).mp rfl;have a2:=(hfP_uniq _ j2 q6).mp rfl
    have b1:=(hfP_uniq _ j2 q7).mp e1.symm;have b2:=(hfP_uniq _ j1 q7).mp e2.symm
    have ht:∀{r s:Fin n} (u v:Fin n),fP u j1=r → fP v j2=r → fP u j2=s → fP v j1=s →
       τ u v j1=j2 ∧ τ u v j2=j1:=fun u v r1 r2 r3 r4 =>
     ⟨(fP u).injective (by
       change fP u ((fP u).symm (fP v j1)) = _;rw[apply_symm_apply,r4,r3]),
      (fP u).injective (by
       change fP u ((fP u).symm (fP v j2)) = _;rw[apply_symm_apply,r2,r1])⟩
    rcases lt_or_gt_of_ne e8 with h|h
    · dsimp only;rw[if_pos h]
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
       mem_filter.mpr ⟨mem_univ _,hj,ht _ _ a1 a2 b1 b2⟩⟩
    · dsimp only;rw[if_neg (not_lt_of_gt h)]
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
       mem_filter.mpr ⟨mem_univ _,hj,ht _ _ b2 b1 a2 a1⟩⟩)
   (fun⟨⟨q6,q7⟩,⟨j1,j2⟩⟩ q4 ⟨⟨i1',i2'⟩,⟨j1',j2'⟩⟩ q5 he=>by
    rcases(mem_filter.mp q4).2 with⟨eG,_,_,e1,e2⟩
    rcases(mem_filter.mp q5).2 with⟨eF,_,_,e1',e2'⟩
    have ej:(j1,j2)=(j1',j2'):=by
     dsimp only at he
     split_ifs at he<;>exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
    rcases Prod.mk.inj ej with⟨rfl,rfl⟩
    have es:({A0 q6 j1,A0 q6 j2}:Finset (Fin n))={A0 i1' j1,A0 i1' j2}:=by
     dsimp only at he
     by_cases c1:A0 q6 j1<A0 q6 j2<;>by_cases c2:A0 i1' j1<A0 i1' j2 <;>
      simp only[c1,c2,↓reduceIte,Sigma.mk.inj_iff,Prod.mk.injEq]at he
     · rw[he.1.1,he.1.2]
     · rw[he.1.1,he.1.2,pair_comm]
     · rw[he.1.1,he.1.2,pair_comm]
     · rw[he.1.1,he.1.2]
    have hm:A0 q6 j1∈({A0 i1' j1,A0 i1' j2}:Finset (Fin n)):=es▸mem_insert_self _ _
    simp only[mem_insert,mem_singleton]at hm
    rcases hm with h|h
    · have r1:q6=i1':=((hfP_uniq _ j1 q6).mp h).symm.trans ((hfP_uniq _ j1 i1').mp rfl)
      subst r1
      have r2:q7=i2':=((hfP_uniq _ j2 q7).mp e1.symm).symm.trans ((hfP_uniq _ j2 i2').mp e1'.symm)
      rw[r2]
    · have r1:q6=i2':=((hfP_uniq _ j1 q6).mp (h.trans e2')).symm.trans
        ((hfP_uniq _ j1 i2').mp rfl)
      have r2:q7=i1':=((hfP_uniq _ j2 q7).mp (e1.symm.trans h)).symm.trans
       ((hfP_uniq _ j2 i1').mp rfl)
      exact absurd (lt_trans (r1▸eG) (r2▸eF)) (lt_irrefl _))
   (fun⟨⟨p,q⟩,⟨j1,j2⟩⟩ hs=>by
    rcases mem_sigma.mp hs with⟨d9,hj⟩
    have hlt:=(mem_filter.mp d9).2
    rcases(mem_filter.mp hj).2 with⟨ef,t1,t2⟩
    have e1 : fP q j1 = fP p j2:=(fP p).symm.injective
     ((show(fP p).symm (fP q j1)=j2 from t1).trans ((fP p).symm_apply_apply j2).symm)
    have e2 : fP q j2 = fP p j1:=(fP p).symm.injective
     ((show(fP p).symm (fP q j2)=j1 from t2).trans ((fP p).symm_apply_apply j1).symm)
    set u := fP p j1;set v := fP p j2;have hu1:A0 u j1=p:=q0 p j1
    have hu2:A0 u j2=q:=e2▸q0 q j2;have hv1:A0 v j1=q:=e1▸q0 q j1
    have hv2:A0 v j2=p:=q0 p j2;have huv:u≠v:=fun e=>ne_of_lt hlt (hu1.symm.trans (e▸hv1))
    rcases lt_or_gt_of_ne huv with h|h
    · refine⟨((u,v),(j1,j2)),mem_filter.mpr ⟨mem_univ _,h,ef,
        by rw[hu1,hu2];exact ne_of_lt hlt,hu1.trans hv2.symm,hu2.trans hv1.symm⟩,?_⟩
      dsimp only;simp only[hu1,hu2,hlt,↓reduceIte]
    · refine⟨((v,u),(j1,j2)),mem_filter.mpr ⟨mem_univ _,h,ef,
        by rw[hv1,hv2];exact ne_of_gt hlt,hv1.trans hu2.symm,hv2.trans hu1.symm⟩,?_⟩
      dsimp only;simp only[hv1,hv2,not_lt_of_gt hlt,↓reduceIte])
 let E:Finset (Fin n×Fin n):=UP.filter (fun pq=>Perm.sign (τ pq.1 pq.2)=1)
 let Ppos:Finset (Fin n):=univ.filter (fun p=>Perm.sign (fP p)=1)
 let Pneg:Finset (Fin n):=univ.filter (fun p=>¬Perm.sign (fP p)=1);set a:=Ppos.card;set b:=Pneg.card
 have hab:a+b=n:=(card_filter_add_card_filter_not (s:=univ)
  (fun p:Fin n=>Perm.sign (fP p)=1)).trans (card_fin n)
 have hsgn_eq:∀p q,Perm.sign (τ p q)=1↔Perm.sign (fP p)=Perm.sign (fP q):=fun p q=>by
  simp only[τ,map_mul,map_inv]
  rcases Int.units_eq_one_or (Perm.sign (fP p))with h1|h1 <;>
   rcases Int.units_eq_one_or (Perm.sign (fP q))with h2|h2 <;>
   rw[h1,h2]<;>norm_num
 have hEc:2*E.card=a*(a-1)+b*(b-1):=by
  have hsub:∀S:Finset (Fin n),
    2*(UP.filter (fun pq=>pq.1∈S∧pq.2∈S)).card=S.card*(S.card-1):=fun S=>by
   let O:=(S ×ˢ S).filter (fun pq=>pq.1≠pq.2)
   have hOc:O.card=S.card*(S.card-1):=by
    have hdiag:((S ×ˢ S).filter (fun pq=>¬pq.1≠pq.2)).card=S.card:=card_bij (fun pq _ => pq.1)
     (fun pq h=>(mem_product.mp (mem_filter.mp h).1).1)
     (fun q8 q4 q9 q5 e=>Prod.ext e (by
      have e1:=Classical.not_not.mp (mem_filter.mp q4).2
      have e2:=Classical.not_not.mp (mem_filter.mp q5).2
      exact e1.symm.trans (e.trans e2)))
     (fun x hx=>⟨(x,x),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,not_not.mpr rfl⟩,rfl⟩)
    have hs:=card_filter_add_card_filter_not (s:=S ×ˢ S) (fun pq=>pq.1≠pq.2)
    rw[hdiag,card_product]at hs
    cases hc:S.card with
    | zero=>simp only[hc,zero_mul]at hs ⊢;omega
    | succ m =>
     change O.card+S.card=S.card*S.card at hs;rw[hc]at hs;simp only[Nat.add_sub_cancel]at hs ⊢
     have : (m+1)*(m+1)=(m+1)*m+(m+1):=by ring
     omega
   rw[←hOc,mul_comm,←Fintype.card_bool,←card_univ,←card_product]
   exact card_bij (fun⟨pq,fl⟩ _=>if fl then(pq.2,pq.1)else pq) (fun⟨⟨u,v⟩,fl⟩ h=>by
     rcases mem_filter.mp (mem_product.mp h).1 with⟨ew,hu,hv⟩
     have hlt:=(mem_filter.mp ew).2
     cases fl
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,ne_of_lt hlt⟩
     · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,ne_of_gt hlt⟩)
    (fun⟨⟨qc,qe⟩,l⟩ q4 ⟨⟨qd,v2⟩,o⟩ q5 he=>by
     have l1:=(mem_filter.mp (mem_filter.mp (mem_product.mp q4).1).1).2
     have l2:=(mem_filter.mp (mem_filter.mp (mem_product.mp q5).1).1).2
     cases l<;>cases o<;>simp only[Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]at he
     · rw[he.1,he.2]
     · exfalso;rw[he.1,he.2]at l1;exact lt_asymm l1 l2
     · exfalso;rw[he.1,he.2]at l1;exact lt_asymm l1 l2
     · rw[he.1,he.2])
    (fun⟨u,v⟩ ho=>by
     rcases mem_filter.mp ho with⟨eC,e8⟩
     rcases mem_product.mp eC with⟨hu,hv⟩
     rcases lt_or_gt_of_ne e8 with h|h
     · exact⟨((u,v),false),mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hu,hv⟩,mem_univ _⟩,rfl⟩
     · exact⟨((v,u),true),mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hv,hu⟩,mem_univ _⟩,rfl⟩)
  have hpart:E=UP.filter (fun pq=>pq.1∈Ppos∧pq.2∈Ppos) ∪ UP.filter (fun pq=>pq.1∈Pneg∧pq.2∈Pneg):=by
   ext⟨u,v⟩;simp only[E,Ppos,Pneg,mem_union,mem_filter,mem_univ,true_and,hsgn_eq]
   by_cases h1:Perm.sign (fP u)=1<;>by_cases h2:Perm.sign (fP v)=1
   · exact⟨fun h=>Or.inl ⟨h.1,h1,h2⟩,fun h=>⟨h.elim And.left And.left,h1.trans h2.symm⟩⟩
   · exact⟨fun h=>absurd (h.2.symm.trans h1) h2,
      fun h=>h.elim (fun k=>absurd k.2.2 h2) (fun k=>absurd h1 k.2.1)⟩
   · exact⟨fun h=>absurd (h.2.trans h2) h1,
      fun h=>h.elim (fun k=>absurd k.2.1 h1) (fun k=>absurd h2 k.2.2)⟩
   · have n1:=(Int.units_eq_one_or _).resolve_left h1
     have n2:=(Int.units_eq_one_or _).resolve_left h2
     exact⟨fun h=>Or.inr ⟨h.1,h1,h2⟩,fun h=>⟨h.elim And.left And.left,n1.trans n2.symm⟩⟩
  rw[hpart,card_union_of_disjoint (disjoint_left.mpr fun pq q4 q5=>by
   have m1:Perm.sign (fP pq.1)=1:=(mem_filter.mp (mem_filter.mp q4).2.1).2
   have m2:¬Perm.sign (fP pq.1)=1:=(mem_filter.mp (mem_filter.mp q5).2.1).2
   exact m2 m1),mul_add,hsub,hsub]
 rw[hdev_eq]
 refine⟨fun ek ee => ?_,fun eE eD => ?_,fun ee => ?_⟩
 · have hsum_le:2*intercalateCount A0≤UP.card*(n-3)-2*E.card:=by
     have h1:(∑pq∈UP,2*au (τ pq.1 pq.2))+(∑pq∈UP,
       if Perm.sign (τ pq.1 pq.2)=1 then 2 else 0)≤∑_pq∈UP,(n-3):=by
      rw[←sum_add_distrib];refine sum_le_sum fun pq d9 => ?_
      have hb:=(aE (τ pq.1 pq.2) (hder pq.1 pq.2 (ne_of_lt (mem_filter.mp d9).2))).2.1 ek ee
      split_ifs at hb ⊢<;>omega
     rw[sum_const,smul_eq_mul,←sum_filter,
      show UP.filter (fun pq=>Perm.sign (τ pq.1 pq.2)=1)=E from rfl,sum_const,smul_eq_mul]at h1
     rw[hint_sum];omega
   have hE2:(n-1)^2≤4*E.card:=by
    have hzi:((n:ℤ)-1)^2≤2*((a:ℤ)*(a-1)+(b:ℤ)*(b-1)):=by
     have hnz:(n:ℤ)=a+b:=by exact_mod_cast hab.symm
     have hsq:0≤((a:ℤ)-(b:ℤ))^2-1:=by
      have hod:(a+b) % 2=1:=by omega
      have e8:(a:ℤ)≠(b:ℤ):=by omega
      have h1:(1:ℤ) ≤ |(a:ℤ)-b| := Int.one_le_abs (sub_ne_zero.mpr e8)
      nlinarith only[sq_abs ((a:ℤ)-b),h1]
     nlinarith only[hnz,hsq]
    have h2E:(2*((a:ℤ)*(a-1)+(b:ℤ)*(b-1)))=4*(E.card:ℤ):=by
     have ha1:(a:ℤ)*((a:ℤ)-1)=((a*(a-1):ℕ):ℤ):=by
      cases a with|zero=>simp|succ t=>simp only[Nat.add_sub_cancel];push_cast;ring
     have hb1:(b:ℤ)*((b:ℤ)-1)=((b*(b-1):ℕ):ℤ):=by
      cases b with|zero=>simp|succ t=>simp only[Nat.add_sub_cancel];push_cast;ring
     rw[ha1,hb1];exact_mod_cast (by omega:2*(a*(a-1)+b*(b-1))=4*E.card)
    rw[h2E]at hzi
    have hnn:(((n-1)^2:ℕ):ℤ)=((n:ℤ)-1)^2:=by rw[Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_one]
    exact_mod_cast (hnn▸hzi)
   rw[hUPc]at hsum_le
   have hmul3:n.choose 2*(n-3)+3*n.choose 2=n*n.choose 2:=by
    rw[mul_comm (n.choose 2),←add_mul,show n-3+3=n from by omega]
   have h2le:2*intercalateCount A0+2*E.card≤n.choose 2*(n-3):=by
    have h1:(∑pq∈UP,2*au (τ pq.1 pq.2))+(∑pq∈UP,
      if Perm.sign (τ pq.1 pq.2)=1 then 2 else 0)≤∑_pq∈UP,(n-3):=by
     rw[←sum_add_distrib];refine sum_le_sum fun pq d9 => ?_
     have hb:=(aE (τ pq.1 pq.2) (hder pq.1 pq.2 (ne_of_lt (mem_filter.mp d9).2))).2.1 ek ee
     split_ifs at hb ⊢<;>omega
    rw[sum_const,smul_eq_mul,←sum_filter,
     show UP.filter (fun pq=>Perm.sign (τ pq.1 pq.2)=1)=E from rfl,
     sum_const,smul_eq_mul,hUPc,←hint_sum,mul_comm E.card 2]at h1
    exact h1
   omega
 · have hsum_le:2*intercalateCount A0≤UP.card*n-4*E.card:=by
     have h1:(∑pq∈UP,2*au (τ pq.1 pq.2))+(∑pq∈UP,
       if Perm.sign (τ pq.1 pq.2)=1 then 4 else 0)≤∑_pq∈UP,n:=by
      rw[←sum_add_distrib];refine sum_le_sum fun pq d9 => ?_
      have hd:=aE (τ pq.1 pq.2) (hder pq.1 pq.2 (ne_of_lt (mem_filter.mp d9).2))
      split_ifs with hs
      · have:=hd.2.2 eE eD hs;omega
      · have:=hd.1;omega
     rw[sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul]at h1
     have hE1:(UP.filter (fun pq=>Perm.sign (τ pq.1 pq.2)=1)).card=E.card:=rfl
     rw[hE1,mul_comm E.card 4,←hint_sum]at h1;omega
   have hE4:n*(n-2)≤4*E.card:=by
    have hzi:(n:ℤ)*((n:ℤ)-2)≤2*((a:ℤ)*(a-1)+(b:ℤ)*(b-1)):=by
     have hnz:(n:ℤ)=a+b:=by exact_mod_cast hab.symm
     nlinarith only[hnz,sq_nonneg ((a:ℤ)-b)]
    have ha1:(a:ℤ)*((a:ℤ)-1)=((a*(a-1):ℕ):ℤ):=by
     cases a with|zero=>simp|succ t=>simp only[Nat.add_sub_cancel];push_cast;ring
    have hb1:(b:ℤ)*((b:ℤ)-1)=((b*(b-1):ℕ):ℤ):=by
     cases b with|zero=>simp|succ t=>simp only[Nat.add_sub_cancel];push_cast;ring
    rw[ha1,hb1]at hzi
    have h1:(n*(n-2):ℕ)≤2*(a*(a-1)+b*(b-1)):=by
     have hc:(((n*(n-2):ℕ):ℤ))=(n:ℤ)*((n:ℤ)-2):=by
      rw[Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat]
     exact_mod_cast (hc▸hzi)
    omega
   have h4le:4*E.card≤n*n.choose 2:=by
    have hleU:E.card≤n.choose 2:=hUPc▸card_le_card (filter_subset _ _)
    exact(Nat.mul_le_mul_left 4 hleU).trans (Nat.mul_le_mul_right _ (by omega))
   rw[hUPc,mul_comm (n.choose 2)]at hsum_le;omega
 · subst ee
   have h5c:(5:ℕ).choose 2=10:=rfl
   have hsum_le:2*intercalateCount A0≤20-2*E.card:=by
    have h1:(∑pq∈UP,2*au (τ pq.1 pq.2))+(∑pq∈UP,
      if Perm.sign (τ pq.1 pq.2)=1 then 2 else 0)≤∑_pq∈UP,2:=by
     rw[←sum_add_distrib];refine sum_le_sum fun pq d9 => ?_
     have hb:=(aE (τ pq.1 pq.2) (hder pq.1 pq.2 (ne_of_lt (mem_filter.mp d9).2))).2.1 rfl le_rfl
     split_ifs at hb ⊢<;>omega
    rw[sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul,hUPc,h5c]at h1
    have hE1:(UP.filter (fun pq=>Perm.sign (τ pq.1 pq.2)=1)).card=E.card:=rfl
    rw[hE1,mul_comm E.card 2,←hint_sum]at h1;omega
   have h5cyc:∀γ : Perm (Fin 5),(∀x,γ x≠x)→(∀x,γ (γ x)≠x) →
     ∃e : ZMod 5≃Fin 5,(∀i,e.symm (γ (e i))=i+1)∧Perm.sign γ = 1:=by
    intro γ h1 h2
    have h3:(γ ^ 3) 0≠0:=fun e3=>by
     let R:=((univ.erase (0:Fin 5)).erase (γ 0)).erase (γ (γ 0))
     have hRc:R.card=2:=by
      rw[card_erase_of_mem (mem_erase.mpr ⟨h1 (γ 0),mem_erase.mpr ⟨h2 0,mem_univ _⟩⟩),
       card_erase_of_mem (mem_erase.mpr ⟨h1 0,mem_univ _⟩),card_erase_of_mem (mem_univ 0),card_fin]
     rcases card_eq_two.mp hRc with⟨u,v,_,eg⟩
     have hm:∀x∈R,γ x∈R:=fun x hx=>by
      simp only[R,mem_erase,mem_univ,and_true]at hx ⊢
      exact⟨fun c=>hx.2.1 (γ.injective c),fun c=>hx.2.2 (γ.injective c),
       fun c=>hx.1 (γ.injective (c.trans e3.symm))⟩
     have mu:=hm u (eg▸mem_insert_self u {v})
     have mv:=hm v (eg▸mem_insert_of_mem (mem_singleton_self v))
     rw[eg,mem_insert,mem_singleton]at mu mv
     exact h2 u (by rw[mu.resolve_left (h1 u),mv.resolve_right (h1 v)])
    have hne13:∀d:ℕ,1≤d→d≤3→(γ ^ d) 0≠0:=fun d d1 d3=>by
     rcases(by omega:d=1∨d=2∨d=3)with rfl|rfl|rfl
     · simpa only[pow_one] using h1 0
     · rw[sq];exact h2 0
     · exact h3
    have h4:(γ ^ 4) 0≠0:=fun e4=>by
     let C:=(range 4).image (fun m=>(γ ^ m) 0)
     have hCc:C.card=4:=by
      rw[card_image_of_injOn (fun a ha b hb c=>by
       have la:=mem_range.mp ha;have lb:=mem_range.mp hb
       by_contra hab
       rcases lt_or_gt_of_ne hab with h|h
       · exact hne13 (b-a) (by omega) (by omega) ((γ ^ a).injective (by
           change((γ ^ a)*(γ ^ (b-a))) 0 = _
           rw[←pow_add,Nat.add_sub_of_le (le_of_lt h),c]))
       · exact hne13 (a-b) (by omega) (by omega) ((γ ^ b).injective (by
           change((γ ^ b)*(γ ^ (a-b))) 0 = _
           rw[←pow_add,Nat.add_sub_of_le (le_of_lt h),c.symm]))),card_range]
     rcases card_eq_one.mp (show(univ\C).card=1 from by
      rw[card_sdiff_of_subset (subset_univ C),card_fin,hCc])with⟨w,hw⟩
     have hwC:w ∉ C:=(Finset.mem_sdiff.mp (hw▸mem_singleton_self w)).2
     have hgw : γ w ∉ C:=fun hc=>hwC (by
      rcases mem_image.mp hc with⟨m,hm,em⟩
      have lm:=mem_range.mp hm
      rcases(by omega:m=0∨m=1∨m=2∨m=3)with rfl|rfl|rfl|rfl
      · have h4' : γ ((γ ^ 3) 0)=0:=by change(γ * γ ^ 3) 0=0;rwa[←pow_succ']
        have h0':(0:Fin 5) = γ w:=em;exact mem_image.mpr ⟨3,by simp,γ.injective (h4'.trans h0')⟩
      · exact mem_image.mpr ⟨0,by simp,γ.injective em⟩
      · exact mem_image.mpr ⟨1,by simp,γ.injective em⟩
      · exact mem_image.mpr ⟨2,by simp,γ.injective em⟩)
     exact h1 w (mem_singleton.mp (hw▸Finset.mem_sdiff.mpr ⟨mem_univ _,hgw⟩))
    have hne14:∀d:ℕ,1≤d→d≤4→(γ ^ d) 0≠0:=fun d d1 d4 =>
     if h:d≤3 then hne13 d d1 h else(show d=4 from by omega)▸h4
    have hinj:Injective (fun i:ZMod 5=>(γ ^ i.val) 0):=fun i j c=>by
     have li:=i.val_lt;have lj:=j.val_lt
     by_contra hij
     have hv:i.val≠j.val:=fun k=>hij (val_injective 5 k)
     rcases lt_or_gt_of_ne hv with h|h
     · exact hne14 (j.val-i.val) (by omega) (by omega) ((γ ^ i.val).injective (by
         change((γ ^ i.val)*(γ ^ (j.val-i.val))) 0=(γ ^ i.val) 0
         rw[←pow_add,Nat.add_sub_of_le (le_of_lt h)];exact c.symm))
     · exact hne14 (i.val-j.val) (by omega) (by omega) ((γ ^ j.val).injective (by
         change((γ ^ j.val)*(γ ^ (i.val-j.val))) 0=(γ ^ j.val) 0
         rw[←pow_add,Nat.add_sub_of_le (le_of_lt h)];exact c))
    let e:ZMod 5≃Fin 5:=ofBijective _
     ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩)
    have h5:(γ ^ 5) 0=0:=by
     obtain⟨i,hi⟩:=e.surjective ((γ ^ 5) 0)
     have li:=i.val_lt
     by_cases h0:i.val=0
     · change(γ ^ i.val) 0 = _ at hi;rw[h0,pow_zero]at hi;exact hi.symm
     · exact absurd ((γ ^ i.val).injective (show((γ ^ i.val)*(γ ^ (5-i.val))) 0 = _ from by
        rw[←pow_add,show i.val+(5-i.val)=5 from by omega];exact hi.symm))
        (hne14 (5-i.val) (by omega) (by omega))
    have e6:∀i:ZMod 5,e.symm (γ (e i))=i+1:=fun i=>e.injective (by
     rw[e.apply_symm_apply];change(γ * γ ^ i.val) 0=(γ ^ (i+1).val) 0
     rw[←pow_succ'];fin_cases i<;>first|rfl|exact h5)
    have hsgn:Perm.sign γ = 1:=by
     have hconj:e.symm.permCongr γ = swap (0:ZMod 5) 4*(swap 0 3*(swap 0 2*swap 0 1)):=by
      ext i;change e.symm (γ (e i)) = _;rw[e6];fin_cases i<;>rfl
     have hsw:∀x:ZMod 5,(0:ZMod 5)≠x → Perm.sign (swap (0:ZMod 5) x) = -1:=fun _ h=>Perm.sign_swap h
     rw[←Perm.sign_permCongr e.symm γ,hconj];simp only[map_mul]
     rw[hsw 4 (fun k=>by cases congrArg ZMod.val k),hsw 3 (fun k=>by cases congrArg ZMod.val k),
      hsw 2 (fun k=>by cases congrArg ZMod.val k),
      hsw 1 (fun k=>by cases congrArg ZMod.val k)]
     rfl
    exact⟨e,e6,hsgn⟩
   have hnot23:¬((a=2∧b=3)∨(a=3∧b=2)):=by
    have hno:∀(Q P:Finset (Fin 5)),Q.card=2→P.card=2→Disjoint Q P →
      (∀x∈Q,∀y∈Q,Perm.sign (fP x)=Perm.sign (fP y)) →
      (∀x∈Q,∀y∈P,Perm.sign (fP x)≠Perm.sign (fP y))→False:=by
     intro Q P eJ e9 et eH eo
     rcases card_eq_two.mp eJ with⟨qa,qb,e7,rfl⟩
     rcases card_eq_two.mp e9 with⟨q8,q9,eh,rfl⟩
     have hno2:∀γ : Perm (Fin 5),(∀x,γ x≠x)→au γ = 0→∀x,γ (γ x)≠x:=fun γ hd h0 x c=>by
      have hp:0<au γ:=by
       rcases lt_or_gt_of_ne (hd x).symm with h|h
       · exact card_pos.mpr
          ⟨(x,γ x),mem_filter.mpr ⟨mem_univ _,h,rfl,c⟩⟩
       · exact card_pos.mpr
          ⟨(γ x,x),mem_filter.mpr ⟨mem_univ _,h,c,rfl⟩⟩
      omega
     have Z:Perm.sign (τ qa qb)=1:=(hsgn_eq qa qb).mpr (eH qa (by simp) qb (by simp))
     have Y:au (τ qa qb)=0:=by
      have:=(aE (τ qa qb) (hder qa qb e7)).2.1 rfl le_rfl
      rw[if_pos Z]at this;omega
     rcases h5cyc (τ qa qb) (hder qa qb e7) (hno2 _ (hder qa qb e7) Y)with⟨e,e6,_⟩
     have h3c:∀p∈({q8,q9}:Finset (Fin 5)),
       (univ.filter (fun i:ZMod 5=>e.symm (τ qa p (e i))=i+3)).card=3:=by
      intro p hp;have ne1:qa≠p:=fun c=>disjoint_left.mp et (by simp) (c▸hp)
      have ne2:qb≠p:=fun c=>disjoint_left.mp et (by simp) (c▸hp)
      have hns:Perm.sign (τ qa p)≠1:=fun c=>eo qa (by simp) p hp ((hsgn_eq qa p).mp c)
      have htp:0<au (τ qa p):=Nat.pos_of_ne_zero fun h0=>by
       rcases h5cyc _ (hder qa p ne1) (hno2 _ (hder qa p ne1) h0)with⟨_,_,hs⟩
       exact hns hs
      obtain⟨⟨x,_⟩,hx⟩:=card_pos.mp htp
      rcases(mem_filter.mp hx).2 with⟨_,ex,ey⟩
      let σ : Perm (ZMod 5):=e.trans ((τ qa p).trans e.symm);let u:ZMod 5:=e.symm x
      have hd:∀i:ZMod 5,σ i≠i ∧ σ i≠i+1:=fun i=>⟨fun c=>hder qa p ne1 (e i) (e.symm.injective
         ((show e.symm (τ qa p (e i))=i from c).trans (e.symm_apply_apply i).symm)),
       fun c=>ne2 ((q0 qb (e i)).symm.trans (by
        have hte : τ qa p (e i) = τ qa qb (e i) :=
         e.symm.injective ((show e.symm (τ qa p (e i))=i+1 from c).trans (e6 i).symm)
        have hpe : fP p (e i) = fP qb (e i):=(fP qa).symm.injective hte
        rw[←hpe];exact q0 p (e i)))⟩
      have huu : σ (σ u)=u:=by simp only[σ,u,trans_apply,apply_symm_apply,ex,ey]
      have hz5:∀x:ZMod 5,x=0∨x=1∨x=2∨x=3∨x=4:=fun x=>by
       fin_cases x
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      have hdu : σ u=u+2 ∨ σ u=u+3:=by
       have hd' : σ u=u+(σ u-u):=by ring
       rcases hz5 (σ u-u)with e0|e0|e0|e0|e0<;>rw[e0]at hd'
       · rw[add_zero]at hd';exact absurd hd' (hd u).1
       · exact absurd hd' (hd u).2
       · exact Or.inl hd'
       · exact Or.inr hd'
       · exfalso;rw[hd']at huu
         exact(hd (u+4)).2 (huu.trans (by rw[add_assoc];exact(add_zero u).symm))
      let v:ZMod 5:=if σ u=u+2 then u else u+3
      have hv0 : σ v=v+2 ∧ σ (v+2)=v:=by
       rcases hdu with c|c
       · simp only[v,c,↓reduceIte,true_and];rwa[←c]
       · have nc : σ u≠u+2:=by
           rw[c];intro k;cases congrArg ZMod.val (add_left_cancel k)
         simp only[v,nc,↓reduceIte,show u+3+2=u from by
          rw[add_assoc];exact add_zero u]
         rw[←c,huu,c];exact⟨by ring,rfl⟩
      let w:Perm (ZMod 5) :=
       { toFun:=fun i => σ (v+i)-v,invFun:=fun i => σ.symm (v+i)-v
         left_inv:=fun i=>by dsimp only;rw[add_sub_cancel,σ.symm_apply_apply,add_sub_cancel_left]
         right_inv:=fun i=>by
           dsimp only;rw[add_sub_cancel,σ.apply_symm_apply,add_sub_cancel_left] }
      have hw:∀i,w i≠i∧w i≠i+1:=fun i =>
       ⟨fun c=>(hd (v+i)).1 (by change σ (v+i)-v=i at c;linear_combination c),
        fun c=>(hd (v+i)).2 (by change σ (v+i)-v=i+1 at c;linear_combination c)⟩
      have w0:w 0=2:=by change σ (v+0)-v=2;rw[add_zero,hv0.1];ring
      have w2:w 2=0:=by change σ (v+2)-v=0;rw[hv0.2,sub_self]
      have hne_w:∀i j:ZMod 5,i≠j→w i≠w j:=fun _ _ h c=>h (w.injective c)
      have w3:w 3=1:=by
       rcases hz5 (w 3)with c|c|c|c|c
       · exact absurd (c.trans w2.symm) (hne_w 3 2 fun k=>by cases congrArg ZMod.val k)
       · exact c
       · exact absurd (c.trans w0.symm) (hne_w 3 0 fun k=>by cases congrArg ZMod.val k)
       · exact absurd c (hw 3).1
       · exact absurd c (hw 3).2
      have w1:w 1=4:=by
       rcases hz5 (w 1)with c|c|c|c|c
       · exact absurd (c.trans w2.symm) (hne_w 1 2 fun k=>by cases congrArg ZMod.val k)
       · exact absurd c (hw 1).1
       · exact absurd c (hw 1).2
       · exfalso
         rcases hz5 (w 4)with d|d|d|d|d
         · exact(hw 4).2 d
         · exact hne_w 4 3 (fun k=>by cases congrArg ZMod.val k) (d.trans w3.symm)
         · exact hne_w 4 0 (fun k=>by cases congrArg ZMod.val k) (d.trans w0.symm)
         · exact hne_w 4 1 (fun k=>by cases congrArg ZMod.val k) (d.trans c.symm)
         · exact(hw 4).1 d
       · exact c
      have w4:w 4=3:=by
       rcases hz5 (w 4)with d|d|d|d|d
       · exact absurd d (hw 4).2
       · exact absurd (d.trans w3.symm) (hne_w 4 3 fun k=>by cases congrArg ZMod.val k)
       · exact absurd (d.trans w0.symm) (hne_w 4 0 fun k=>by cases congrArg ZMod.val k)
       · exact d
       · exact absurd d (hw 4).1
      have hwc:(univ.filter (fun i:ZMod 5=>w i=i+3)).card=3:=by
       have hs:univ.filter (fun i:ZMod 5=>w i=i+3)={1,2,3}:=by
        ext i;simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
        rcases hz5 i with rfl|rfl|rfl|rfl|rfl
        · rw[w0];constructor
          · intro k;cases congrArg ZMod.val k
          · intro k;rcases k with k|k|k<;>cases congrArg ZMod.val k
        · rw[w1];exact⟨fun _ => Or.inl rfl,fun _ => rfl⟩
        · rw[w2];exact⟨fun _ => Or.inr (Or.inl rfl),fun _ => rfl⟩
        · rw[w3];exact⟨fun _ => Or.inr (Or.inr rfl),fun _ => rfl⟩
        · rw[w4];constructor
          · intro k;cases congrArg ZMod.val k
          · intro k;rcases k with k|k|k<;>cases congrArg ZMod.val k
       rw[hs];rfl
      rw[←hwc]
      exact card_bij (fun i _ => i-v) (fun i hi=>mem_filter.mpr ⟨mem_univ _,by
        have c : σ i=i+3:=(mem_filter.mp hi).2
        change σ (v+(i-v))-v=i-v+3;rw[add_sub_cancel,c];ring⟩)
       (fun _ _ _ _ c=>sub_left_inj.mp c)
       (fun i hi=>⟨v+i,mem_filter.mpr ⟨mem_univ _,by
        have c : σ (v+i)-v=i+3:=(mem_filter.mp hi).2
        change σ (v+i)=v+i+3;linear_combination c⟩,add_sub_cancel_left v i⟩)
     let S1:=univ.filter (fun i:ZMod 5=>e.symm (τ qa q8 (e i))=i+3)
     let S2:=univ.filter (fun i:ZMod 5=>e.symm (τ qa q9 (e i))=i+3)
     have hd12:Disjoint S1 S2:=disjoint_left.mpr fun i h1 h2=>eh (by
      have c : fP q8 (e i) = fP q9 (e i):=(fP qa).symm.injective (e.symm.injective
       ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
      exact(q0 q8 (e i)).symm.trans (by rw[c];exact q0 q9 (e i)))
     have h6:(S1∪S2).card=6:=by rw[card_union_of_disjoint hd12,h3c q8 (by simp),h3c q9 (by simp)]
     have h5:(S1∪S2).card≤5:=(card_le_univ _).trans (le_of_eq rfl);omega
    rintro(⟨ha2,hb3⟩|⟨ha3,hb2⟩)
    · obtain⟨P,hP,e9⟩:=Finset.exists_subset_card_eq (s:=Pneg) (by omega:2≤b)
      exact hno Ppos P ha2 e9 (disjoint_left.mpr fun _ h1 h2 =>
          (mem_filter.mp (hP h2)).2 (mem_filter.mp h1).2)
        (fun _ h1 _ h2=>(mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
        (fun _ h1 _ h2 c=>(mem_filter.mp (hP h2)).2 (c.symm.trans (mem_filter.mp h1).2))
    · obtain⟨P,hP,e9⟩:=Finset.exists_subset_card_eq (s:=Ppos) (by omega:2≤a)
      exact hno Pneg P hb2 e9 (disjoint_left.mpr fun _ h1 h2 =>
          (mem_filter.mp h1).2 (mem_filter.mp (hP h2)).2)
        (fun _ h1 _ h2=>((Int.units_eq_one_or _).resolve_left
          (mem_filter.mp h1).2).trans ((Int.units_eq_one_or _).resolve_left
            (mem_filter.mp h2).2).symm)
        (fun _ h1 _ h2 c=>(mem_filter.mp h1).2 (c.trans (mem_filter.mp (hP h2)).2))
   have hE6:6≤E.card:=by
    rcases(by omega:(a=0∧b=5)∨(a=1∧b=4)∨((a=2∧b=3)∨(a=3∧b=2)) ∨
     (a=4∧b=1)∨(a=5∧b=0))with⟨ha,hb⟩|⟨ha,hb⟩|h|⟨ha,hb⟩|⟨ha,hb⟩
    · simp only[ha,hb]at *;omega
    · simp only[ha,hb]at *;omega
    · exact absurd h hnot23
    · simp only[ha,hb]at *;omega
    · simp only[ha,hb]at *;omega
   rw[h5c]at hdual;omega
private def bj (a b c d e : Fin 5) (j : Fin 5) : Fin 5 :=
 match j.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
private def dm (i : Fin (1 * 5)) : Fin 5 → Fin 5 :=
 match i.1 with
 | 0 => bj 0 1 2 3 4 | 1 => bj 1 0 3 4 2 | 2 => bj 2 3 4 0 1 | 3 => bj 3 4 1 2 0 | _ => bj 4 2 0 1 3
private def bR (i : Fin (3 * 5)) : Fin 5 → Fin 5 :=
 match i.1 with
 | 0 => bj 0 1 3 4 2 | 1 => bj 0 2 1 4 3 | 2 => bj 0 2 4 3 1
 | 3 => bj 1 3 2 0 4 | 4 => bj 1 3 4 2 0 | 5 => bj 1 4 0 2 3
 | 6 => bj 2 0 1 3 4 | 7 => bj 2 0 4 1 3 | 8 => bj 2 4 3 1 0
 | 9 => bj 3 1 0 2 4 | 10 => bj 3 1 2 4 0 | 11 => bj 3 4 0 1 2
 | 12 => bj 4 0 2 3 1 | 13 => bj 4 2 3 0 1 | _ => bj 4 3 1 0 2
private def dV (a b : ℕ) : ℕ := a - b + (b - a)
private theorem c7 (a b : ℕ) : Int.natAbs ((a : ℤ) - (b : ℤ)) = dV a b := by dsimp only[dV];omega
private def b6 : (m : ℕ) → (Fin m → ℕ) → ℕ
 | 0, _ => 0 | m + 1, f => b6 m (fun i => f i.castSucc) + f (Fin.last m)
private theorem bq {m : ℕ} (f : Fin m → ℕ) : (∑ i : Fin m, f i) = b6 m f := by
 induction m with
 | zero=>exact Finset.sum_empty|succ m ih=>rw[Fin.sum_univ_castSucc,ih];rfl
private def d6 {m n : ℕ} (A : Fin m → Fin n → Fin n) : ℕ :=
 let biv (j1 j2 p q : Fin n) : ℕ :=
  b6 m (fun i => if (A i j1).1 == p.1 && (A i j2).1 == q.1 then 1 else 0)
 b6 n (fun j1 => b6 n (fun j2 =>
  if j1.1 < j2.1 then
   b6 n (fun p => b6 n (fun q =>
    if p.1 < q.1 then dV (biv j1 j2 p q) (biv j1 j2 q p) else 0))
  else 0))
private theorem bk {m n : ℕ} (A : Fin m → Fin n → Fin n) : ursDeviation A = d6 A := by
 have hbiv:∀j1 j2 p q:Fin n,bivariateFreq A j1 j2 p q =
   b6 m (fun i=>if(A i j1).1 == p.1 && (A i j2).1 == q.1 then 1 else 0):=by
  intro j1 j2 p q;rw[bivariateFreq,card_filter,←bq];refine sum_congr rfl fun i _ => ?_
  by_cases h1:A i j1=p<;>by_cases h2:A i j2=q
  · simp only[h1,h2,and_self,↓reduceIte,beq_self_eq_true,Bool.and_self]
  · have h2':((A i j2).1 == q.1)=false:=beq_false_of_ne fun e=>h2 (Fin.ext e)
    simp only[h1,h2,and_false,↓reduceIte,h2',Bool.and_false,Bool.false_eq_true]
  · have h1':((A i j1).1 == p.1)=false:=beq_false_of_ne fun e=>h1 (Fin.ext e)
    simp only[h1,h2,false_and,↓reduceIte,h1',Bool.false_and,Bool.false_eq_true]
  · have h1':((A i j1).1 == p.1)=false:=beq_false_of_ne fun e=>h1 (Fin.ext e)
    simp only[h1,h2,false_and,↓reduceIte,h1',Bool.false_and,Bool.false_eq_true]
 dsimp only[ursDeviation,d6];simp only[sum_filter,c7,hbiv,Fin.lt_def]
 rw[bq];refine congrArg (b6 n) (funext fun j1 => ?_)
 rw[bq];refine congrArg (b6 n) (funext fun j2 => ?_)
 split_ifs
 · rw[bq];refine congrArg (b6 n) (funext fun p => ?_)
   exact bq _
 · rfl
private theorem bD {n k : ℕ} (A : Fin (k * n) → Fin n → Fin n) (l : ∀ (i : Fin (k * n)) (p : Fin n),
      b6 n (fun j => if (A i j).1 == p.1 then 1 else 0) = 1)
    (o : ∀ (j p : Fin n), b6 (k * n) (fun i => if (A i j).1 == p.1 then 1 else 0) = k) :
    IsFreqRect n k A := by
  have hcard:∀{m:ℕ} (f:Fin m→Fin n) (p:Fin n),(univ.filter (fun x:Fin m=>f x=p)).card =
        b6 m (fun x=>if(f x).1 == p.1 then 1 else 0):=fun f p=>by
    rw[card_filter,←bq];refine sum_congr rfl fun x _ => ?_
    by_cases h:f x=p
    · simp only[h,↓reduceIte,beq_self_eq_true]
    · simp only[h,↓reduceIte,beq_false_of_ne (fun e=>h (Fin.ext e)),Bool.false_eq_true]
  refine⟨fun i=>(Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun p => ?_,rfl⟩,
    fun j p=>(hcard (fun i=>A i j) p).trans (o j p)⟩
  obtain⟨j,hj⟩:=card_pos.mp (by rw[hcard (A i) p,l i p];omega)
  exact⟨j,(mem_filter.mp hj).2⟩
end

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
  have heul:∀n k:ℕ,3≤n→Odd n→Odd k→3*n.choose 2≤minURSDeviation n k:=fun n k hn hon hok=>by
      rcases ap (k:=k) (by omega:1≤n)with⟨A,hA,hd⟩
      exact hd▸cY hn hon hok hA
  have h1m4:∀n:ℕ,5≤n→n % 4=1→3*n.choose 2+(n-1)^2/2≤minURSDeviation n 1:=fun n hn hm=>by
    rcases ap (n:=n) (k:=1) (by omega)with⟨A,hA,hd⟩
    exact hd▸(bi (by omega) hA).1 hm hn
  have hstep2:∀n k₀ d:ℕ,3≤n→minURSDeviation n k₀ ≤ d→∀u:ℕ,minURSDeviation n (k₀ + 2*u)≤d:=by
    intro n k₀ d hn hd u
    have h2:minURSDeviation n 2=0 :=
      (minURSDeviation_zero_iff_and_phase_transition.2.2.2.2.1 n 2 (by omega) (by omega)).mpr
        (Or.inr (Or.inl ⟨1,rfl⟩))
    induction u with
    | zero=>simpa only[mul_zero,add_zero] using hd
    | succ u ih =>
      rw[Nat.mul_succ,←add_assoc]
      exact(bn (n:=n) (k₁ := k₀ + 2*u) (k₂ := 2) (by omega)).trans
        (by rw[h2,add_zero];exact ih)
  have h3:∀k:ℕ,Odd k→minURSDeviation 3 k=9:=fun k hk=>by
    have hlo:9≤minURSDeviation 3 k:=by
      simpa only[show 3*(3:ℕ).choose 2=9 from rfl] using
        heul 3 k le_rfl ⟨1,rfl⟩ hk
    have h1:minURSDeviation 3 1≤9:=by
      let A3:Fin (1*3)→Fin 3→Fin 3:=fun i j=>⟨(i.1+j.1) % 3,by omega⟩
      have hfr3':IsFreqRect 3 1 A3:=bD A3 (fun i p=>by fin_cases i<;>fin_cases p<;>rfl)
        (fun j p=>by fin_cases j<;>fin_cases p<;>rfl)
      have hd:ursDeviation A3=9:=by rw[bk];rfl
      exact hd▸aT hfr3'
    rcases hk with⟨u,rfl⟩
    have hhi:minURSDeviation 3 (1+2*u)≤9:=hstep2 3 1 9 le_rfl h1 u;rw[add_comm]at hhi;omega
  have h5_1:minURSDeviation 5 1=42:=by
    have hlo:42≤minURSDeviation 5 1:=by
      rcases ap (n:=5) (k:=1) (by omega)with⟨A,hA,hd⟩
      exact hd▸(bi (by omega) hA).2.2 rfl
    have hfr:IsFreqRect 5 1 dm:=bD dm (fun i p=>by fin_cases i<;>fin_cases p<;>rfl)
      (fun j p=>by fin_cases j<;>fin_cases p<;>rfl)
    have hhi:minURSDeviation 5 1≤42:=by
      have hd:ursDeviation dm=42:=by rw[bk];rfl
      exact hd▸aT hfr
    omega
  have hfr3:IsFreqRect 5 3 bR:=bD bR (fun i p=>by fin_cases i<;>fin_cases p<;>rfl)
    (fun j p=>by fin_cases j<;>fin_cases p<;>rfl)
  have hd3:ursDeviation bR=30:=by rw[bk];rfl
  have hinj3:Function.Injective bR:=fun i₁ i₂ he=>by
    let code:(Fin 5→Fin 5)→ℕ:=fun r=>(r 0).1*25+(r 1).1*5+(r 2).1
    have hc:code (bR i₁)=code (bR i₂):=congrArg code he
    fin_cases i₁<;>fin_cases i₂<;>first|rfl|cases hc
  have h5_k:∀k:ℕ,3≤k→Odd k→minURSDeviation 5 k=30:=fun k hk hok=>by
    have hlo:30≤minURSDeviation 5 k:=by
      simpa only[show 3*(5:ℕ).choose 2=30 from rfl] using
        heul 5 k (by omega) ⟨2,rfl⟩ hok
    rcases hok with⟨u,rfl⟩
    have hu1:1≤u:=by omega
    have hhi:=hstep2 5 3 30 (by omega) (hd3▸aT hfr3) (u-1)
    rw[show 3+2*(u-1)=2*u+1 from by omega]at hhi;omega
  exact⟨heul,h1m4,h3,h5_1,h5_k,⟨bR,hfr3,hinj3,hd3⟩⟩
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem bN {G : Type*} [Fintype G] [DecidableEq G] (inst : Group G) :
    let m : G → G → G := @HMul.hMul G G G (@instHMul G inst.toMul)
    let e : G := @One.one G inst.toOne
    let bv : G → G → G → G → ℕ := fun j1 j2 p q =>
      (univ.filter (fun i : G => m i j1 = p ∧ m i j2 = q)).card
    let n : ℕ := Fintype.card G;let I : ℕ := (univ.filter (fun g : G => m g g = e)).card
    (∀ i : G, Bijective (m i)) ∧
    (∀ j p : G, (univ.filter (fun i : G => m i j = p)).card = 1) ∧
    (∑ j1 : G, ∑ j2 ∈ univ.filter (fun j : G => j ≠ j1),∑ p : G, ∑ q : G,
        Int.natAbs ((bv j1 j2 p q : ℤ) - (bv j1 j2 q p : ℤ))) =
      2 * n ^ 2 * (n - I) ∧
    ((∃ a : G, m a a ≠ e) → 4 * I ≤ 3 * n) := by
  let _ : Group G:=inst;intro m e bv n I;have hm:∀x y:G,m x y=x*y:=fun _ _ => rfl
  have he:e=1:=rfl;have hrow:∀i:G,Bijective (m i):=fun i=>(Equiv.mulLeft i).bijective
  have hcol:∀j p:G,(univ.filter (fun i:G=>m i j=p)).card=1:=fun j p=>by
    rw[card_eq_one];refine⟨p*j⁻¹,?_⟩
    ext i;simp only[hm,mem_filter,mem_univ,true_and,mem_singleton]
    exact⟨fun h=>by rw[←h,mul_inv_cancel_right],fun h=>by rw[h,inv_mul_cancel_right]⟩
  have hbiv:∀j1 j2 p q:G,j1≠j2→bv j1 j2 p q = if p*(j1⁻¹ * j2)=q then 1 else 0:=by
    intro j1 j2 p q _
    have hiff:∀i:G,(m i j1=p∧m i j2=q)↔(i=p*j1⁻¹ ∧ p*(j1⁻¹ * j2)=q):=fun i=>by
        simp only[hm]
        refine⟨fun⟨h1,h2⟩ => ?_,fun⟨h1,h2⟩ => ?_⟩
        · have hi:i=p*j1⁻¹:=by rw[←h1,mul_inv_cancel_right]
          exact⟨hi,by rw[←mul_assoc,←hi,h2]⟩
        · exact⟨by rw[h1,inv_mul_cancel_right],by rw[h1,mul_assoc,h2]⟩
    dsimp only[bv];simp only[hiff]
    split_ifs with h
    · simp only[h,and_true,Finset.filter_eq',mem_univ,↓reduceIte,card_singleton]
    · simp only[h,and_false,Finset.filter_false,card_empty]
  have hpair:∀j1 j2:G,j1≠j2→(∑p:G,∑q:G,Int.natAbs ((bv j1 j2 p q:ℤ)-(bv j1 j2 q p:ℤ))) =
      if(j1⁻¹ * j2)*(j1⁻¹ * j2)=1 then 0 else 2*n:=fun j1 j2 d9=>by
    have hb':∀p q,bv j1 j2 p q = _:=fun p q=>hbiv j1 j2 p q d9
    simp only[hb']
    set d:G:=j1⁻¹ * j2
    by_cases hd2:d*d=1
    · rw[if_pos hd2]
      refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
      have hsym:p*d=q↔q*d=p:=⟨fun h=>by rw[←h,mul_assoc,hd2,mul_one],
         fun h=>by rw[←h,mul_assoc,hd2,mul_one]⟩
      by_cases h:p*d=q
      · simp only[h,hsym.mp h,↓reduceIte,sub_self,Int.natAbs_zero]
      · have h':¬q*d=p:=fun c=>h (hsym.mpr c);simp only[h,h',↓reduceIte,sub_self,Int.natAbs_zero]
    · rw[if_neg hd2]
      have hterm:∀p q:G,Int.natAbs (((if p*d=q then 1 else 0:ℕ):ℤ) -
            ((if q*d=p then 1 else 0:ℕ):ℤ)) =
          (if q=p*d then 1 else 0)+(if q=p*d⁻¹ then 1 else 0):=fun p q=>by
        have hne_d:p*d≠p*d⁻¹:=fun c=>hd2 (by
            calc d*d=d*d⁻¹ := congrArg (d * ·) (mul_left_cancel c)
              _ = 1:=mul_inv_cancel d)
        have hqd:q*d=p↔q=p*d⁻¹ :=
          ⟨fun c=>by rw[←c,mul_inv_cancel_right],fun c=>by rw[c,inv_mul_cancel_right]⟩
        by_cases h1:p*d=q
        · have h2:q≠p*d⁻¹:=fun c=>hne_d (h1.trans c)
          rw[if_pos h1,if_neg (mt hqd.mp h2),if_pos h1.symm,if_neg h2];rfl
        · by_cases h2:q=p*d⁻¹
          · rw[if_neg h1,if_pos (hqd.mpr h2),if_neg (fun c=>h1 c.symm),if_pos h2];rfl
          · have h1':q≠p*d:=fun c=>h1 c.symm
            simp only[h1,h1',hqd.not.mpr h2,h2,↓reduceIte];rfl
      rw[sum_congr rfl (fun p _ => sum_congr rfl fun q _ => hterm p q)]
      simp only[sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
        sum_const,card_univ,smul_eq_mul,mul_one]
      exact(two_mul n).symm
  have hsum:(∑j1:G,∑j2∈univ.filter (fun j:G=>j≠j1),∑p:G,∑q:G,
        Int.natAbs ((bv j1 j2 p q:ℤ)-(bv j1 j2 q p:ℤ))) =
      2*n^2*(n-I):=by
    have hinner:∀j1:G,(∑j2∈univ.filter (fun j:G=>j≠j1),
          if(j1⁻¹ * j2)*(j1⁻¹ * j2)=1 then 0 else 2*n)=(n-I)*(2*n):=fun j1=>by
      have hall:(∑j2:G,if(j1⁻¹ * j2)*(j1⁻¹ * j2)=1 then 0 else 2*n) =
          ∑j2∈univ.filter (fun j:G=>j≠j1),
            if(j1⁻¹ * j2)*(j1⁻¹ * j2)=1 then 0 else 2*n:=by
        symm;refine Finset.sum_subset (subset_univ _) fun j2 _ hj => ?_
        have hje:j2=j1:=Classical.not_not.mp fun c=>hj (mem_filter.mpr ⟨mem_univ _,c⟩)
        simp only[hje,inv_mul_cancel,one_mul,↓reduceIte]
      rw[←hall]
      have hbij:(∑j2:G,if(j1⁻¹ * j2)*(j1⁻¹ * j2)=1 then 0 else 2*n) =
          ∑d:G,if d*d=1 then 0 else 2*n :=
        Fintype.sum_equiv (Equiv.mulLeft j1⁻¹) _ _ fun _ => rfl
      rw[hbij]
      have hcnt:(univ.filter (fun d:G=>¬d*d=1)).card=n-I:=by
        have hs:=card_filter_add_card_filter_not (s:=(univ:Finset G)) (fun d:G=>d*d=1)
        have hIe:(univ.filter (fun d:G=>d*d=1)).card=I:=rfl
        rw[hIe,card_univ]at hs;change _ = n-I;omega
      have hite:∀d:G,(if d*d=1 then 0 else 2*n) =
          if ¬d*d=1 then 2*n else 0:=fun d=>by by_cases c:d*d=1<;>simp[c]
      simp only[hite,←sum_filter,sum_const,hcnt,smul_eq_mul]
    rw[sum_congr rfl (fun j1 _ =>
        (sum_congr rfl fun j2 hj=>hpair j1 j2 (mem_filter.mp hj).2.symm).trans
          (hinner j1)),sum_const,card_univ,smul_eq_mul]
    change n*((n-I)*(2*n))=2*n^2*(n-I);ring
  have h34:(∃a : G,m a a≠e)→4*I≤3*n:=by
    rintro⟨a,ha⟩
    change a*a≠1 at ha
    by_contra hgt
    let H:Finset G:=univ.filter (fun g:G=>g*g=1)
    let H':Finset G:=H.map ⟨fun g=>a⁻¹ * g,mul_right_injective a⁻¹⟩
    have hHc:H.card=I:=rfl;have hH'c:H'.card=I:=card_map _
    have hmem':∀x:G,x∈H'↔(a*x)*(a*x)=1:=fun x=>by
      simp only[H',H,Finset.mem_map,mem_filter,mem_univ,true_and,Embedding.coeFn_mk]
      exact⟨fun⟨g,hg,hx⟩=>by rwa[←hx,mul_inv_cancel_left],fun hx=>⟨a*x,hx,inv_mul_cancel_left a x⟩⟩
    have hun:(H∪H').card≤n:=(card_le_univ _).trans (le_of_eq rfl)
    have hint:n<2*(H∩H').card:=by have:=card_union_add_card_inter H H';omega
    obtain⟨o,l⟩:=card_pos.mp (by omega:0<(H∩H').card)
    have hinv_a:∀x∈H∩H',x*a*x=a⁻¹ ∧ x⁻¹ = x:=fun x hx=>by
      rcases mem_inter.mp hx with⟨h1,h2⟩
      have hx2:x*x=1:=(mem_filter.mp h1).2;have hax:(a*x)*(a*x)=1:=(hmem' x).mp h2
      have hxi:x⁻¹ = x:=mul_left_cancel (a:=x) (by rw[mul_inv_cancel,hx2])
      refine⟨mul_right_cancel (b:=a) (by
        rw[inv_mul_cancel]
        calc x*a*x*a=x*(a*x*(a*x))*x:=by
              conv_lhs=>rw[←mul_one (x*a*x*a),←hx2]
              simp only[mul_assoc]
          _ = 1:=by rw[hax,mul_one,hx2]),hxi⟩
    let K:Subgroup G :=
      { carrier:={g:G|g*a=a*g}
        one_mem':=(one_mul a).trans (mul_one a).symm
        mul_mem':=fun {u v} hu hv=>by change u*v*a=a*(u*v);rw[mul_assoc,hv,←mul_assoc,hu,mul_assoc]
        inv_mem':=fun {u} hu=>by
          change u⁻¹ * a=a*u⁻¹
          exact mul_left_cancel (a:=u) (mul_right_cancel (b:=u) (by
            calc u*(u⁻¹ * a)*u=a*u:=by rw[←mul_assoc u u⁻¹,mul_inv_cancel,one_mul]
              _ = u*a:=hu.symm
              _ = u*(a*u⁻¹)*u:=by simp only[mul_assoc,inv_mul_cancel,mul_one])) }
    classical
    let KS:Finset G:=univ.filter (·∈K)
    have hKge:(H∩H').card≤KS.card:=card_le_card_of_injOn (fun x=>x*o)
        (fun x hx=>mem_filter.mpr ⟨mem_univ _,by
          rcases hinv_a x hx with⟨e1,i1⟩
          rcases hinv_a o l with⟨e0,i0⟩
          have hx2:x*x=1:=(mem_filter.mp (mem_inter.mp hx).1).2
          have hx02:o*o=1:=(mem_filter.mp (mem_inter.mp l).1).2
          have e1':x*a⁻¹ * x=a:=by
            have h:=congrArg (fun g:G=>g⁻¹) e1
            simp only[mul_inv_rev,inv_inv,i1]at h;rwa[←mul_assoc]at h
          change x*o*a=a*(x*o)
          calc x*o*a=x*(o*a*o)*o:=by
                simp only[mul_assoc,hx02,mul_one]
            _ = (x*a⁻¹ * x)*(x*o):=by rw[e0];simp only[mul_assoc];rw[←mul_assoc x x o,hx2,one_mul]
            _ = a*(x*o):=by rw[e1']⟩)
        (fun _ _ _ _ c=>mul_right_cancel c)
    have hdvd:KS.card∣n:=by
      have hc:Fintype.card K=KS.card:=Fintype.card_subtype _
      have hd:Fintype.card K∣Fintype.card G:=by
        simpa only[Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card K
      rwa[hc]at hd
    have hn_pos:0<n:=Fintype.card_pos_iff.mpr ⟨a⟩
    rcases hdvd with⟨q,hq⟩
    have hq1:q=1:=by
      rcases(by omega:q=0∨q=1∨2≤q)with rfl|rfl|hq2
      · rw[mul_zero]at hq;omega
      · rfl
      · have : KS.card*2≤KS.card*q:=Nat.mul_le_mul_left _ hq2;omega
    rw[hq1,mul_one]at hq
    have hKall:KS=univ:=eq_of_subset_of_card_le (subset_univ _) (by rw[card_univ];exact le_of_eq hq)
    have Y:o∈H∧o∈H':=mem_inter.mp l;have Z:o∈KS:=by rw[hKall];exact mem_univ o
    have hcomm:o*a=a*o:=(mem_filter.mp Z).2
    have hax2:(a*o)*(a*o)=a*a:=by
      calc a*o*(a*o)=a*(o*a)*o:=by simp only[mul_assoc]
        _ = a*a*(o*o):=by rw[hcomm];simp only[mul_assoc]
        _ = a*a:=by rw[(mem_filter.mp Y.1).2,mul_one]
    exact ha (hax2.symm.trans ((hmem' o).mp Y.2))
  exact⟨hrow,hcol,hsum,h34⟩
private theorem cP {m n : ℕ} (A : Fin m → Fin n → Fin n) :
    (∑ j1 : Fin n, ∑ j2 ∈ univ.filter (fun j : Fin n => j ≠ j1),∑ p : Fin n, ∑ q : Fin n,
        Int.natAbs ((bivariateFreq A j1 j2 p q : ℤ) - (bivariateFreq A j1 j2 q p : ℤ))) =
    4 * ursDeviation A := by
  have hsym_pq:∀f:Fin n→Fin n→ℕ,(∀p q,f p q=f q p)→(∀p,f p p=0)→(∑p:Fin n,∑q:Fin n,f p q) =
        2*∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),f p q:=by
    intro f o Y
    have hsplit:∀p:Fin n,(∑q:Fin n,f p q)=(∑q∈univ.filter (fun s:Fin n=>p<s),f p q) +
        (∑q∈univ.filter (fun s:Fin n=>s<p),f p q):=fun p=>by
      rw[←sum_union (disjoint_left.mpr fun q h1 h2 =>
        lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
      symm;refine Finset.sum_subset (subset_univ _) fun q _ l => ?_
      have hpq:q=p:=by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h|h
        · exact l (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        · exact l (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw[hpq,Y]
    simp only[hsplit,sum_add_distrib,two_mul];refine congrArg (_ + ·) ?_
    simp only[sum_filter];rw[sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _=>by split_ifs<;>[exact o q p;rfl]
  have hpq:∀j1 j2:Fin n,(∑p:Fin n,∑q:Fin n,
        Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ))) =
      2*∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
        Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ)) :=
    fun j1 j2=>hsym_pq _ (fun p q=>by
      rw[←Int.natAbs_neg,neg_sub]) (fun p=>by rw[sub_self,Int.natAbs_zero])
  let g:Fin n→Fin n→ℕ:=fun j1 j2=>if j1=j2 then 0 else
    ∑p:Fin n,∑q∈univ.filter (fun s:Fin n=>p<s),
      Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ))
  have hgs:∀j1 j2,g j1 j2=g j2 j1:=fun j1 j2=>by
    by_cases h:j1=j2
    · rw[h]
    · have h':j2≠j1:=Ne.symm h
      simp only[g,h,h',↓reduceIte];refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      have hb:∀u v,bivariateFreq A j1 j2 u v=bivariateFreq A j2 j1 v u:=fun u v =>
        congrArg Finset.card (filter_congr fun i _ => and_comm)
      rw[hb p q,hb q p,←Int.natAbs_neg,neg_sub]
  have hlhs:(∑j1:Fin n,∑j2∈univ.filter (fun j:Fin n=>j≠j1),∑p:Fin n,∑q:Fin n,
        Int.natAbs ((bivariateFreq A j1 j2 p q:ℤ)-(bivariateFreq A j1 j2 q p:ℤ))) =
      2*∑j1:Fin n,∑j2:Fin n,g j1 j2:=by
    rw[mul_sum];refine sum_congr rfl fun j1 _ => ?_
    rw[sum_congr rfl (fun j2 _ => hpq j1 j2),←mul_sum];refine congrArg (2 * ·) ?_
    simp only[g,sum_filter]
    exact sum_congr rfl fun j2 _=>by
      by_cases h:j1=j2
      · simp only[h,ne_eq,not_true_eq_false,↓reduceIte]
      · have h':j2≠j1:=Ne.symm h;simp only[h,h',ne_eq,not_false_eq_true,↓reduceIte]
  rw[hlhs,hsym_pq g hgs (fun j=>by simp only[g,↓reduceIte]),←mul_assoc]
  change 4 * _ = 4*ursDeviation A
  refine congrArg (4 * ·) (sum_congr rfl fun j1 _ => sum_congr rfl fun j2 hj => ?_)
  simp only[g,ne_of_lt (mem_filter.mp hj).2,↓reduceIte]
private theorem b8 (m k n : ℕ) [NeZero m] (hc : 2 * m * 2 ^ k = n) :
  ∃ inst : Group (Fin n),(univ.filter (fun g : Fin n =>
    cayleySquare inst g g = @One.one (Fin n) inst.toOne)).card =
   (univ.filter (fun p : Bool × ZMod m =>
    (if p.1 then p.2 - p.2 else p.2 + p.2) = 0)).card * 2 ^ k := by
 let G0:=(Bool×ZMod m)×(Fin k→ZMod 2)
 let inst0:Group G0 :=
  { mul:=fun x y =>
      ((xor x.1.1 y.1.1,if x.1.1 then x.1.2-y.1.2 else x.1.2+y.1.2),x.2+y.2)
    mul_assoc:=fun⟨⟨bx,ax⟩,vx⟩ ⟨⟨by',ay⟩,vy⟩ ⟨⟨bz,az⟩,vz⟩ =>
      Prod.ext (Prod.ext (Bool.xor_assoc bx by' bz) (by
        cases bx<;>cases by'
        · change(ax+ay)+az=ax+(ay+az);abel
        · change(ax+ay)-az=ax+(ay-az);abel
        · change(ax-ay)-az=ax-(ay+az);abel
        · change(ax-ay)+az=ax-(ay-az);abel))
        (add_assoc vx vy vz)
    one:=((false,0),0)
    one_mul:=fun⟨⟨bx,ax⟩,vx⟩=>Prod.ext (Prod.ext (Bool.false_xor bx) (zero_add ax))
      (zero_add vx)
    mul_one:=fun⟨⟨bx,ax⟩,vx⟩=>Prod.ext (Prod.ext (Bool.xor_false bx)
      (Bool.casesOn bx (add_zero ax) (sub_zero ax))) (add_zero vx)
    inv:=fun x=>((x.1.1,if x.1.1 then x.1.2 else -x.1.2),x.2)
    inv_mul_cancel:=fun⟨⟨bx,ax⟩,vx⟩=>Prod.ext (Prod.ext (Bool.xor_self bx)
      (Bool.casesOn bx (neg_add_cancel ax) (sub_self ax)))
      (funext fun i=>bC (vx i)) }
 have hc0:Fintype.card G0=Fintype.card (Fin n):=by
  simp only[G0,Fintype.card_prod,Fintype.card_bool,ZMod.card,Fintype.card_fun,Fintype.card_fin,hc]
 let e:G0≃Fin n:=Fintype.equivOfCardEq hc0;let _ : Group G0:=inst0
 let mulF:Fin n→Fin n→Fin n:=fun x y=>e (e.symm x*e.symm y)
 let invF:Fin n→Fin n:=fun x=>e (e.symm x)⁻¹
 let npF:ℕ→Fin n→Fin n:=fun r x=>Nat.rec (e 1) (fun _ acc=>mulF acc x) r
 let inst:Group (Fin n) :=
  { mul:=mulF
    mul_assoc:=fun x y z=>show e (e.symm (e _) * _)=e (_ * e.symm (e _))from by
      rw[e.symm_apply_apply,e.symm_apply_apply,mul_assoc]
    one:=e 1
    one_mul:=fun x=>show e (e.symm (e 1)*e.symm x)=x from by
      rw[e.symm_apply_apply,one_mul,e.apply_symm_apply]
    mul_one:=fun x=>show e (e.symm x*e.symm (e 1))=x from by
      rw[e.symm_apply_apply,mul_one,e.apply_symm_apply]
    npow:=npF,npow_zero:=fun _ => rfl,npow_succ:=fun _ _ => rfl
    inv:=invF
    div:=fun x y=>mulF x (invF y),div_eq_mul_inv:=fun _ _ => rfl
    zpow:=fun r x=>match r with
      | Int.ofNat u=>npF u x|Int.negSucc u=>invF (npF (u+1) x)
    zpow_zero':=fun _ => rfl,zpow_succ':=fun _ _ => rfl,zpow_neg':=fun _ _ => rfl
    inv_mul_cancel:=fun x=>show e (e.symm (e (e.symm x)⁻¹)*e.symm x)=e 1 from by
      rw[e.symm_apply_apply,inv_mul_cancel] }
 refine⟨inst,?_⟩
 let S:=univ.filter (fun p:Bool×ZMod m=>(if p.1 then p.2-p.2 else p.2+p.2)=0)
 have hprod:(S ×ˢ (univ:Finset (Fin k→ZMod 2))).card=S.card*2^k:=by
  rw[card_product,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]
 rw[←hprod]
 refine card_bij (fun g _ => e.symm g) (fun g hg=>by
   have he:e.symm g*e.symm g=1:=e.injective (mem_filter.mp hg).2
   exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (Prod.mk.inj (Prod.mk.inj he).1).2⟩,mem_univ _⟩)
  (fun _ _ _ _ c=>e.symm.injective c)
  (fun⟨⟨b,a⟩,v⟩ hp=>⟨e ((b,a),v),mem_filter.mpr ⟨mem_univ _,by
   have ha:(if b then a-a else a+a)=0:=(mem_filter.mp (mem_product.mp hp).1).2
   have hv:v+v=0:=funext fun i=>bC (v i)
   change e (e.symm (e ((b,a),v))*e.symm (e ((b,a),v)))=e ((false,0),0);rw[e.symm_apply_apply]
   exact congrArg e (Prod.ext (Prod.ext (Bool.xor_self b) ha) hv)⟩,
   e.symm_apply_apply _⟩)
end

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
  have hint:∀(n:ℕ) (A:Fin (1*n)→Fin n→Fin n),IsFreqRect n 1 A→ursDeviation A+2*intercalateCount
        (fun i:Fin n=>A ⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩) =
      n*n.choose 2:=by
    intro n A hA;let A₀ : Fin n→Fin n→Fin n:=fun i=>A ⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩
    have hb:∀j₁ j₂ p q,bivariateFreq A j₁ j₂ p q=bivariateFreq A₀ j₁ j₂ p q :=
      fun j₁ j₂ p q=>Finset.card_bij
        (fun i _ => (⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩:Fin n))
        (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
        (fun i hi=>⟨⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩)
    have hd:ursDeviation A=ursDeviation A₀:=by dsimp only[ursDeviation];simp only[hb]
    by_cases hn0:n=0
    · subst hn0;rfl
    · rw[hd];exact a7 (by omega) hA
  have hcay:∀(n:ℕ) (inst:Group (Fin n)),IsFreqRect n 1 (fun i:Fin (1*n) =>
        cayleySquare inst ⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩) ∧
      2*ursDeviation (cayleySquare inst)=n^2*(n-(Finset.univ.filter (fun g:Fin n =>
          cayleySquare inst g g = @One.one (Fin n) inst.toOne)).card) ∧
      ((∃g : Fin n,cayleySquare inst g g ≠ @One.one (Fin n) inst.toOne) →
        n^3≤8*ursDeviation (cayleySquare inst)):=by
    intro n inst
    rcases bN inst with⟨hrow,hcol,hsum,h34⟩
    have hcs:cayleySquare inst =
        @HMul.hMul (Fin n) (Fin n) (Fin n) (@instHMul (Fin n) inst.toMul) :=
      rfl
    have hfr:IsFreqRect n 1 (fun i:Fin (1*n) =>
        cayleySquare inst ⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩) :=
      ⟨fun i=>hrow _,fun j p=>by
        refine(Finset.card_bij (fun i _ => (⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩:Fin n))
          (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ e=>Fin.ext (by simpa only using congrArg Fin.val e))
          (fun i hi=>⟨⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩)).trans
          (hcol j p)⟩
    have hord:=cP (cayleySquare inst);dsimp only[bivariateFreq]at hord
    rw[hcs,hsum,Fintype.card_fin]at hord
    set I:=(Finset.univ.filter (fun g:Fin n =>
      cayleySquare inst g g = @One.one (Fin n) inst.toOne)).card
    have hform:2*ursDeviation (cayleySquare inst)=n^2*(n-I):=by
      have : 2*(2*ursDeviation (cayleySquare inst))=2*(n^2*(n-I)):=by
        calc 2*(2*ursDeviation (cayleySquare inst))
            = 4*ursDeviation (cayleySquare inst):=by ring
          _ = 2*n^2*(n-I):=hord.symm
          _ = 2*(n^2*(n-I)):=by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    refine⟨hfr,hform,fun hex => ?_⟩
    have h4I:4*I≤3*n:=by have h:=h34 hex;rwa[Fintype.card_fin]at h
    have hsub:n≤4*(n-I):=by omega
    calc n^3=n^2*n:=by ring
      _ ≤ n^2*(4*(n-I)):=Nat.mul_le_mul_left _ hsub
      _ = 4*(n^2*(n-I)):=by ring
      _ = 8*ursDeviation (cayleySquare inst):=by rw[←hform];ring
  have hd4:∃inst : Group (Fin 8),(∃g : Fin 8,cayleySquare inst g g ≠ @One.one (Fin 8) inst.toOne) ∧
      8*ursDeviation (cayleySquare inst)=8^3:=by
    rcases b8 4 0 8 (by norm_num)with⟨inst,hI0⟩
    have hI:(Finset.univ.filter (fun g:Fin 8 =>
        cayleySquare inst g g = @One.one (Fin 8) inst.toOne)).card=6:=by
      rw[hI0,pow_zero,mul_one]
      let Sc:=Finset.univ.filter (fun p:Bool×ZMod 4=>¬(if p.1 then p.2-p.2 else p.2+p.2)=0)
      have hSc2:Sc.card=2:=by
        have he:Sc={(false,1),(false,3)}:=by
          ext⟨b,a⟩;cases b
          · have hmem:((false,a)∈Sc)↔¬a+a=0:=by
              simp only[Sc,Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true,↓reduceIte]
            have hrhs:((false,a)∈({(false,1),(false,3)}:Finset (Bool×ZMod 4)))↔a=1∨a=3:=by
              simp only[Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,true_and]
            rw[hmem,hrhs];fin_cases a
            · exact⟨fun h=>absurd rfl h,
                fun h=>h.elim (fun k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k)
                  (fun k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k)⟩
            · exact⟨fun _ => Or.inl rfl,fun _ k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k⟩
            · exact⟨fun h=>absurd rfl h,
                fun h=>h.elim (fun k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k)
                  (fun k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k)⟩
            · exact⟨fun _ => Or.inr rfl,fun _ k=>by cases congrArg (ZMod.val:ZMod 4→ℕ) k⟩
          · simp only[Sc,Finset.mem_filter,Finset.mem_univ,true_and,↓reduceIte,sub_self,
              not_true_eq_false,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
              reduceCtorEq,false_and,or_self]
        rw[he];exact Finset.card_pair fun k=>by cases congrArg (fun p=>p.2.val) k
      have ht:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Bool×ZMod 4)))
        (fun p=>(if p.1 then p.2-p.2 else p.2+p.2)=0)
      change _ + Sc.card = _ at ht
      rw[hSc2,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card]at ht;omega
    have hne:∃g : Fin 8,cayleySquare inst g g ≠ @One.one (Fin 8) inst.toOne:=by
      by_contra hall;push Not at hall
      have : (Finset.univ.filter (fun g:Fin 8 =>
          cayleySquare inst g g = @One.one (Fin 8) inst.toOne)).card=8:=by
        rw[Finset.filter_true_of_mem (fun g _ => hall g),Finset.card_fin]
      omega
    have hf:=(hcay 8 inst).2.1;rw[hI]at hf
    exact⟨inst,hne,by omega⟩
  have h2m4:∀n:ℕ,6≤n→n % 4=2→n*(n-2)≤minURSDeviation n 1:=fun n hn hm=>by
      rcases ap (n:=n) (k:=1) (by omega)with⟨A,hA,hd⟩
      exact hd▸(bi (by omega) hA).2.1 hm hn
  have hdih:∀s m:ℕ,1≤s→3≤m→Odd m→minURSDeviation (2^s*m) 1≤(2^s*m)^2*(2^s*m-2^s)/4:=by
    intro s m hs hm hom;let _ : NeZero m:=⟨by omega⟩;let n:ℕ:=2^s*m
    have hpow:2*2^(s-1)=2^s:=by
      cases s with|zero=>omega|succ u=>simp only[Nat.add_sub_cancel,pow_succ']
    have hcn:2*m*2^(s-1)=n:=by dsimp only[n];rw[←hpow];ring
    rcases b8 m (s-1) n hcn with⟨inst,hI0⟩
    have hno2:∀a:ZMod m,a+a=0→a=0:=fun a h2=>by
      have hv:(a.val+a.val) % m=0:=by
        simpa only[ZMod.val_add,ZMod.val_zero] using congrArg ZMod.val h2
      have hlt:a.val<m:=a.val_lt
      rcases hom with⟨u,hu⟩
      have h0:a.val=0:=by
        by_cases hle:a.val+a.val<m
        · rw[Nat.mod_eq_of_lt hle]at hv;omega
        · have hsub:a.val+a.val-m<m:=by omega
          have hm1:(a.val+a.val) % m=a.val+a.val-m:=by
            conv_lhs=>rw[show a.val+a.val=m+(a.val+a.val-m)from by omega]
            rw[Nat.add_mod_left,Nat.mod_eq_of_lt hsub]
          omega
      exact ZMod.val_injective m (h0.trans ZMod.val_zero.symm)
    have hSc:(Finset.univ.filter (fun p:Bool×ZMod m =>
        (if p.1 then p.2-p.2 else p.2+p.2)=0)).card=m+1:=by
      let T:Finset (Bool×ZMod m):=insert (false,0)
        (Finset.univ.map ⟨fun a:ZMod m=>(true,a),fun _ _ c=>(Prod.mk.inj c).2⟩)
      have hTe:Finset.univ.filter (fun p:Bool×ZMod m=>(if p.1 then p.2-p.2 else p.2+p.2)=0)=T:=by
        ext⟨b,a⟩;rw[Finset.mem_filter]
        cases b
        · refine⟨fun⟨_,h⟩=>Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (hno2 a h))),
            fun h=>⟨Finset.mem_univ _,?_⟩⟩
          rcases Finset.mem_insert.mp h with e|hm
          · change a+a=0;rw[(Prod.mk.inj e).2,add_zero]
          · rcases Finset.mem_map.mp hm with⟨_,_,c⟩;cases(Prod.mk.inj c).1
        · exact⟨fun _ => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩),
            fun _ => ⟨Finset.mem_univ _,sub_self a⟩⟩
      have hnm:((false,(0:ZMod m)):Bool×ZMod m) ∉
          Finset.univ.map ⟨fun a:ZMod m=>(true,a),fun _ _ c=>(Prod.mk.inj c).2⟩:=by
        intro h;rcases Finset.mem_map.mp h with⟨_,_,c⟩;cases(Prod.mk.inj c).1
      rw[hTe,Finset.card_insert_of_notMem hnm,Finset.card_map,Finset.card_univ,ZMod.card,add_comm]
    have hI:(Finset.univ.filter (fun g:Fin n =>
        cayleySquare inst g g = @One.one (Fin n) inst.toOne)).card=(m+1)*2^(s-1):=by
      rw[hI0,hSc]
    rcases hcay n inst with⟨hfr,hform,_⟩
    let A1:Fin (1*n)→Fin n→Fin n :=
      fun i=>cayleySquare inst ⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩
    have hd_eq:ursDeviation A1=ursDeviation (cayleySquare inst):=by
      have hb:∀j₁ j₂ p q,bivariateFreq A1 j₁ j₂ p q =
          bivariateFreq (cayleySquare inst) j₁ j₂ p q:=fun j₁ j₂ p q =>
        Finset.card_bij (fun i _ => (⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n)⟩:Fin n))
          (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ c=>Fin.ext (by simpa only using congrArg Fin.val c))
          (fun i hi=>⟨⟨i.1,Nat.lt_of_lt_of_eq i.2 (one_mul n).symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩)
      dsimp only[ursDeviation];simp only[hb]
    have h4d:4*ursDeviation A1=n^2*(n-2^s):=by
      rw[hI]at hform;rw[hd_eq]
      have hsub:2*(n-(m+1)*2^(s-1))=n-2^s:=by
        have hle:(m+1)*2^(s-1)≤n:=by
          dsimp only[n];rw[←hpow]
          calc (m+1)*2^(s-1)≤(2*m)*2^(s-1):=Nat.mul_le_mul_right _ (by omega)
            _ = 2*2^(s-1)*m:=by ring
        rw[Nat.mul_sub_left_distrib]
        have h1:2*((m+1)*2^(s-1))=n+2^s:=by dsimp only[n];rw[←hpow];ring
        rw[h1];omega
      calc 4*ursDeviation (cayleySquare inst)
          = 2*(2*ursDeviation (cayleySquare inst)):=by ring
        _ = n^2*(2*(n-(m+1)*2^(s-1))):=by rw[hform];ring
        _ = n^2*(n-2^s):=by rw[hsub]
    have hd_val:ursDeviation A1=n^2*(n-2^s)/4:=by omega
    exact hd_val▸aT hfr
  have h6:24≤minURSDeviation 6 1∧minURSDeviation 6 1≤36:=⟨by simpa using h2m4 6 le_rfl rfl,
     by simpa using hdih 1 3 le_rfl le_rfl ⟨1,rfl⟩⟩
  exact⟨hint,hcay,hd4,h2m4,hdih,h6⟩
section
open Finset Equiv Function Sum ZMod Filter
open Real hiding log_pow
private theorem aN {n k₀ d : ℕ}
  (V0 : Finset (Perm (Fin n))) (ek : V0.card = k₀ * n) (eo : IsSetURS V0)
  (F : Finset (Finset (Perm (Fin n))))
  (d9 : ∀ C ∈ F, C.card = d * n ∧ IsSetURS C)
  (e7 : ∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2)
  (eC : 1 ≤ d * n) {M t : ℕ} (hM : M ≤ (F.filter (fun C => Disjoint C V0)).card)
  (_ht : t ≤ M) :
  M.choose t ≤ (simpleURSSets n (k₀ + d * t)).card := by
 classical
 let Ff:=F.filter (fun C=>Disjoint C V0)
 let phi:Finset (Finset (Perm (Fin n)))→Finset (Perm (Fin n)):=fun S=>V0∪S.biUnion id
 have hinj:Set.InjOn phi (Ff.powersetCard t:Set _):=by
  intro l Y o Z heq;have s1:=(mem_powersetCard.mp Y).1;have s2:=(mem_powersetCard.mp Z).1
  have hsub:∀{A B:Finset (Finset (Perm (Fin n)))},A⊆Ff→B⊆Ff →
    phi A⊆phi B→A⊆B:=fun {A B} hA hB hAB C hCA=>by
   rcases mem_filter.mp (hA hCA)with⟨eg,ew⟩
   obtain⟨g,e6⟩:=card_pos.mp (by rw[(d9 C eg).1];omega)
   have hgB:g∈phi B:=hAB (Finset.mem_union_right _ (mem_biUnion.mpr ⟨C,hCA,e6⟩))
   rcases mem_union.mp hgB with ee|hgU
   · exact absurd ee (disjoint_left.mp ew e6)
   · rcases mem_biUnion.mp hgU with⟨C',e9,ef⟩
     have hC'F:=(mem_filter.mp (hB e9)).1
     by_cases hcc:C=C'
     · exact hcc▸e9
     · exact absurd ef (disjoint_left.mp (e7 C eg C' hC'F hcc) e6)
  exact Finset.Subset.antisymm (hsub s1 s2 (le_of_eq heq)) (hsub s2 s1 (le_of_eq heq.symm))
 have hmem:∀S∈Ff.powersetCard t,phi S∈simpleURSSets n (k₀ + d*t):=fun S hS=>by
  rcases mem_powersetCard.mp hS with⟨e8,et⟩
  have hdV:Disjoint V0 (S.biUnion id):=disjoint_left.mpr fun g ee eh=>by
   rcases mem_biUnion.mp eh with⟨C,hC,e6⟩
   exact disjoint_left.mp (mem_filter.mp (e8 hC)).2.symm ee e6
  have hdS:∀C1∈S,∀C2∈S,C1≠C2→Disjoint C1 C2:=fun C1 Y C2 Z h =>
   e7 C1 (mem_filter.mp (e8 Y)).1 C2 (mem_filter.mp (e8 Z)).1 h
  have hc:(phi S).card=(k₀ + d*t)*n:=by
   change(V0∪S.biUnion id).card = _
   rw[card_union_of_disjoint hdV,card_biUnion (t:=id) hdS,sum_congr rfl (fun C hC =>
     show(id C).card=d*n from(d9 C (mem_filter.mp (e8 hC)).1).1),sum_const,et,smul_eq_mul,ek];ring
  have hurs:IsSetURS (phi S):=cT hdV eo (bY S id hdS (fun C hC=>(d9 C (mem_filter.mp (e8 hC)).1).2))
  dsimp only[simpleURSSets];exact mem_filter.mpr ⟨mem_univ _,hc,hurs⟩
 calc M.choose t≤Ff.card.choose t:=Nat.choose_le_choose t hM
   _ = (Ff.powersetCard t).card:=(card_powersetCard t Ff).symm
   _ ≤ (simpleURSSets n (k₀ + d*t)).card:=card_le_card_of_injOn phi hmem hinj
private theorem bp {n d : ℕ} (F : Finset (Finset (Perm (Fin n))))
  (d9 : ∀ C ∈ F, C.card = d ∧ IsSetURS C)
  (e6 : ∀ C1 ∈ F, ∀ C2 ∈ F, C1 ≠ C2 → Disjoint C1 C2) (hd : 1 ≤ d) :
  2 ^ F.card - 1 ≤ (allSimpleURSSets n).card := by
 classical
 let P:=F.powerset.erase ∅
 have hPc:P.card=2^F.card-1:=by rw[card_erase_of_mem (Finset.empty_mem_powerset F),card_powerset]
 rw[←hPc]
 refine card_le_card_of_injOn (fun S=>S.biUnion id) (fun S hS => ?_) (fun l Y o Z heq => ?_)
 · rcases mem_erase.mp hS with⟨ee,e9⟩
   have hSF:=mem_powerset.mp e9
   obtain⟨C,hC⟩:=nonempty_iff_ne_empty.mpr ee
   obtain⟨g,hg⟩:=card_pos.mp (by rw[(d9 C (hSF hC)).1];omega)
   dsimp only[allSimpleURSSets]
   exact mem_filter.mpr ⟨mem_univ _,⟨g,mem_biUnion.mpr ⟨C,hC,hg⟩⟩,
    bY S id (fun C1 Y C2 Z h=>e6 C1 (hSF Y) C2 (hSF Z) h)
     (fun C1 Y=>(d9 C1 (hSF Y)).2)⟩
 · have s1:=mem_powerset.mp (mem_erase.mp Y).2
   have s2:=mem_powerset.mp (mem_erase.mp Z).2
   have hsub:∀{A B:Finset (Finset (Perm (Fin n)))},A⊆F→B⊆F →
     A.biUnion id⊆B.biUnion id→A⊆B:=fun {A B} hA hB hAB C hCA=>by
    obtain⟨g,e8⟩:=card_pos.mp (by rw[(d9 C (hA hCA)).1];omega)
    rcases mem_biUnion.mp (hAB (mem_biUnion.mpr ⟨C,hCA,e8⟩))with⟨C',e7,ef⟩
    by_cases hcc:C=C'
    · exact hcc▸e7
    · exact absurd ef (disjoint_left.mp (e6 C (hA hCA) C' (hB e7) hcc) e8)
   exact Finset.Subset.antisymm (hsub s1 s2 (le_of_eq heq)) (hsub s2 s1 (le_of_eq heq.symm))
private theorem cI {α : Type*} [DecidableEq α]
  {A B : Finset α} {m : ℕ} (hd : Disjoint A B) (hA : A.card = m) (hB : B.card = m)
  (hm : 1 ≤ m) :
  ((A ∪ B).powerset.filter (fun W => (W ∩ A).card = (W ∩ B).card)).card ≤ 2 ^ (2 * m - 1) := by
 have hbij:((A∪B).powerset.filter (fun W=>(W∩A).card=(W∩B).card)).card =
   ((A∪B).powersetCard m).card :=
  card_bij (fun W _ => (W∩A)∪(B\(W∩B)))
   (fun W hW=>by
    have heq:=(mem_filter.mp hW).2
    have hd':Disjoint (W∩A) (B\(W∩B)):=disjoint_of_subset_left inter_subset_right
     (disjoint_of_subset_right sdiff_subset hd)
    have hle:(W∩B).card≤m:=hB▸card_le_card inter_subset_right
    refine mem_powersetCard.mpr ⟨Finset.union_subset (inter_subset_right.trans subset_union_left)
      (sdiff_subset.trans subset_union_right),?_⟩
    rw[card_union_of_disjoint hd',card_sdiff_of_subset inter_subset_right,hB,heq];omega)
   (fun W1 l W2 o he=>by
    have s1:=mem_powerset.mp (mem_filter.mp l).1;have s2:=mem_powerset.mp (mem_filter.mp o).1
    have eA:W1∩A=W2∩A:=by
     have h:∀W:Finset α,((W∩A)∪(B\(W∩B)))∩A=W∩A:=fun W=>by
      rw[Finset.union_inter_distrib_right,Finset.inter_assoc,Finset.inter_self,
       disjoint_iff_inter_eq_empty.mp
        (disjoint_of_subset_left sdiff_subset hd.symm),Finset.union_empty]
     rw[←h W1,←h W2,he]
    have eB:W1∩B=W2∩B:=by
     have h:∀W:Finset α,B\(((W∩A)∪(B\(W∩B)))∩B)=W∩B:=fun W=>by
      rw[Finset.union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp
        (disjoint_of_subset_left inter_subset_right hd),
       Finset.empty_union,Finset.inter_eq_left.mpr sdiff_subset,
       Finset.sdiff_sdiff_eq_self inter_subset_right]
     rw[←h W1,←h W2,he]
    calc W1=W1∩(A∪B):=(Finset.inter_eq_left.mpr s1).symm
      _ = (W1∩A)∪(W1∩B):=Finset.inter_union_distrib_left _ _ _
      _ = (W2∩A)∪(W2∩B):=by rw[eA,eB]
      _ = W2∩(A∪B):=(Finset.inter_union_distrib_left _ _ _).symm
      _ = W2:=Finset.inter_eq_left.mpr s2)
   (fun U hU=>by
    rcases mem_powersetCard.mp hU with⟨Y,Z⟩
    let W:=(U∩A)∪(B\(U∩B))
    have hWA:W∩A=U∩A:=by
     dsimp only[W];rw[Finset.union_inter_distrib_right,Finset.inter_assoc,
      Finset.inter_self,disjoint_iff_inter_eq_empty.mp
       (disjoint_of_subset_left sdiff_subset hd.symm),Finset.union_empty]
    have hWB:W∩B=B\(U∩B):=by
     dsimp only[W];rw[Finset.union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp
       (disjoint_of_subset_left inter_subset_right hd),
      Finset.empty_union,Finset.inter_eq_left.mpr sdiff_subset]
    have hU_sum:(U∩A).card+(U∩B).card=m:=by
     rw[←card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
       (disjoint_of_subset_right inter_subset_right hd)),
      ←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr Y,Z]
    refine⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Finset.union_subset
     (inter_subset_right.trans subset_union_left)
     (sdiff_subset.trans subset_union_right)),?_⟩,?_⟩
    · rw[hWA,hWB,card_sdiff_of_subset inter_subset_right,hB];omega
    · rw[hWA,hWB,Finset.sdiff_sdiff_eq_self inter_subset_right,
       ←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr Y])
 rw[hbij,card_powersetCard,card_union_of_disjoint hd,hA,hB,←two_mul]
 have hch:(2*m).choose m≤2^(2*m-1):=by
  set K:=2*m-1;set r:=m-1;have hK:2*m=K+1:=by omega
  have hr:m=r+1:=by omega
  rw[hK,hr,Nat.choose_succ_succ,←Nat.sum_range_choose K];have hne:r≠r+1:=by omega
  have hsub:({r,r+1}:Finset ℕ)⊆range (K+1):=fun x hx=>by
   simp only[mem_insert,mem_singleton]at hx;exact mem_range.mpr (by omega)
  simpa only[Finset.sum_pair hne] using Finset.sum_le_sum_of_subset (f:=K.choose) hsub
 exact hch
private theorem cp (n : ℕ) (hn : 3 ≤ n) :
    (allSimpleURSSets n).card < 2 ^ (n.factorial - n.choose 2) := by
  classical
  let z0:Fin n:=⟨0,by omega⟩;let z1:Fin n:=⟨1,by omega⟩
  have hz01:z0≠z1:=fun e=>by cases congrArg Fin.val e
  let UP:Finset (Fin n×Fin n):=univ.filter (fun pq:Fin n×Fin n=>pq.1<pq.2)
  have hUPc:UP.card=n.choose 2:=by
    rw[←bh n,card_filter,Fintype.sum_prod_type];simp only[card_filter]
  let fib:Fin n→Fin n→Finset (Perm (Fin n)):=fun p q =>
    univ.filter (fun g:Perm (Fin n)=>g z0=p∧g z1=q)
  let m:ℕ:=(n-2).factorial;have hm_pos:1≤m:=Nat.factorial_pos _
  have hfib_c:∀p q:Fin n,p≠q→(fib p q).card=m:=fun p q e8=>by
    have h2m:n.factorial=n*(n-1)*m:=by
      dsimp only[m]
      rcases n with _|_|t
      · omega
      · omega
      · simp only[Nat.factorial_succ,Nat.add_sub_cancel]
        change(t+2)*((t+1)*t.factorial)=(t+2)*(t+1)*t.factorial;ring
    have htr:∀u v:Fin n,u≠v→(fib p q).card=(fib u v).card:=fun u v e7=>by
      let qb:Perm (Fin n):=swap p u;let qc:Perm (Fin n):=swap (qb q) v;let σ : Perm (Fin n):=qc*qb
      have q0 : σ p=u:=by
        change qc (qb p)=u;rw[swap_apply_left]
        exact swap_apply_of_ne_of_ne (fun e=>e8 (qb.injective ((swap_apply_left p u).trans e))) e7
      have q4 : σ q=v:=by change qc (qb q)=v;exact swap_apply_left _ _
      exact card_bij (fun g _ => σ * g) (fun g hg=>by
          rcases(mem_filter.mp hg).2 with⟨e0,e1⟩
          exact mem_filter.mpr ⟨mem_univ _,
            by change σ (g z0)=u;rw[e0,q0],by change σ (g z1)=v;rw[e1,q4]⟩)
        (fun _ _ _ _ e=>mul_left_cancel e)
        (fun g hg=>⟨σ⁻¹ * g,by
          rcases(mem_filter.mp hg).2 with⟨e0,e1⟩
          exact mem_filter.mpr ⟨mem_univ _,
            σ.injective (by change σ (σ.symm (g z0)) = σ p;rw[σ.apply_symm_apply,e0,q0]),
            σ.injective (by change σ (σ.symm (g z1)) = σ q;rw[σ.apply_symm_apply,e1,q4])⟩,
          mul_inv_cancel_left σ g⟩)
    let OP:Finset (Fin n×Fin n):=univ.filter (fun uv:Fin n×Fin n=>uv.1≠uv.2)
    have hOPc:OP.card=n*(n-1):=by
      have hd:(univ.filter (fun uv:Fin n×Fin n=>¬uv.1≠uv.2)).card=n:=by
        conv_rhs=>rw[←card_fin n]
        exact card_bij (fun(uv:Fin n×Fin n) _ => uv.1) (fun _ _ => mem_univ _)
          (fun q9 q5 qa q6 e=>Prod.ext e ((Classical.not_not.mp (mem_filter.mp q5).2).symm.trans
              (e.trans (Classical.not_not.mp (mem_filter.mp q6).2))))
          (fun x _ => ⟨(x,x),mem_filter.mpr ⟨mem_univ _,fun h=>h rfl⟩,rfl⟩)
      have hs:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin n×Fin n))) (fun uv=>uv.1≠uv.2)
      rw[hd,card_univ,Fintype.card_prod,Fintype.card_fin]at hs
      have hnn:n*n=n*(n-1)+n:=by
        rcases n with _|t;· omega
        simp only[Nat.add_sub_cancel];ring
      change OP.card+n=n*n at hs;omega
    have hpart:(univ:Finset (Perm (Fin n)))=OP.biUnion (fun uv=>fib uv.1 uv.2):=by
      ext g;simp only[OP,fib,mem_biUnion,mem_filter,mem_univ,true_and]
      exact⟨fun _ => ⟨(g z0,g z1),g.injective.ne hz01,rfl,rfl⟩,fun _ => trivial⟩
    have hpf:(univ:Finset (Perm (Fin n))).card=n.factorial:=by
      rw[card_univ,Fintype.card_perm,Fintype.card_fin]
    have htot:n.factorial=OP.card*(fib p q).card:=by
      rw[←hpf,hpart,card_biUnion (fun q9 _ qa _ h=>disjoint_left.mpr fun g g1 g2=>h
          (Prod.ext ((mem_filter.mp g1).2.1.symm.trans (mem_filter.mp g2).2.1)
            ((mem_filter.mp g1).2.2.symm.trans (mem_filter.mp g2).2.2))),
        sum_congr rfl (fun uv e7=>(htr uv.1 uv.2 (mem_filter.mp e7).2).symm),sum_const,smul_eq_mul]
    rw[hOPc,h2m]at htot
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) htot.symm
  let blk:(Fin n×Fin n)→Finset (Perm (Fin n)):=fun pq=>fib pq.1 pq.2∪fib pq.2 pq.1
  let good:(Fin n×Fin n)→Finset (Finset (Perm (Fin n))):=fun pq =>
    (blk pq).powerset.filter (fun W=>(W∩fib pq.1 pq.2).card=(W∩fib pq.2 pq.1).card)
  have hblk_disj:∀q7∈UP,∀q8∈UP,q7≠q8→Disjoint (blk q7) (blk q8):=by
    intro⟨a₁,Y⟩ q5 ⟨a₂,Z⟩ q6 d9
    have l1:=(mem_filter.mp q5).2;have l2:=(mem_filter.mp q6).2
    refine disjoint_left.mpr fun g g1 g2=>d9 ?_
    have h1':(g z0=a₁ ∧ g z1=Y)∨(g z0=Y∧g z1=a₁):=by
      rcases mem_union.mp g1 with c|c
      · exact Or.inl (mem_filter.mp c).2
      · exact Or.inr (mem_filter.mp c).2
    have h2':(g z0=a₂ ∧ g z1=Z)∨(g z0=Z∧g z1=a₂):=by
      rcases mem_union.mp g2 with c|c
      · exact Or.inl (mem_filter.mp c).2
      · exact Or.inr (mem_filter.mp c).2
    rcases h1' with⟨e0,e1⟩|⟨e0,e1⟩<;>rcases h2' with⟨f0,f1⟩|⟨f0,f1⟩
    · exact Prod.ext (e0.symm.trans f0) (e1.symm.trans f1)
    · exact absurd (lt_trans (e0.symm.trans f0▸l1) (e1.symm.trans f1▸l2)) (lt_irrefl _)
    · exact absurd (lt_trans (e1.symm.trans f1▸l1) (e0.symm.trans f0▸l2)) (lt_irrefl _)
    · exact Prod.ext (e1.symm.trans f1) (e0.symm.trans f0)
  have hprod_le:∀I:Finset (Fin n×Fin n),I⊆UP→((I.biUnion blk).powerset.filter (fun V =>
        ∀pq∈I,(V∩fib pq.1 pq.2).card=(V∩fib pq.2 pq.1).card)).card ≤
      2^(I.card*(2*m-1)):=by
    intro I;induction I using Finset.induction_on with
    | empty =>
      intro _;simp only[Finset.biUnion_empty,Finset.powerset_empty,card_empty,zero_mul,pow_zero]
      exact Finset.card_filter_le _ _
    | @insert a J ha ih =>
      intro e6;have haU:a∈UP:=e6 (mem_insert_self a J)
      have hJU:J⊆UP:=(Finset.subset_insert a J).trans e6;let Ba:=good a
      let BJ:=(J.biUnion blk).powerset.filter (fun V =>
        ∀pq∈J,(V∩fib pq.1 pq.2).card=(V∩fib pq.2 pq.1).card)
      have hdJ:Disjoint (blk a) (J.biUnion blk):=disjoint_left.mpr fun g ef eg=>by
        rcases mem_biUnion.mp eg with⟨b,hb,ee⟩
        exact disjoint_left.mp (hblk_disj a haU b (hJU hb) (fun e=>ha (e▸hb))) ef ee
      have hle_p:(((insert a J).biUnion blk).powerset.filter (fun V =>
          ∀pq∈insert a J,(V∩fib pq.1 pq.2).card=(V∩fib pq.2 pq.1).card)).card ≤
          (Ba ×ˢ BJ).card :=
        card_le_card_of_injOn (fun V=>(V∩blk a,V∩J.biUnion blk))
          (fun V hV=>by
            have hbal:=(mem_filter.mp hV).2;have ha1:fib a.1 a.2⊆blk a:=subset_union_left
            have ha2:fib a.2 a.1⊆blk a:=subset_union_right
            refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,by
                rw[Finset.inter_assoc,Finset.inter_eq_right.mpr ha1,
                  Finset.inter_assoc,Finset.inter_eq_right.mpr ha2]
                exact hbal a (mem_insert_self a J)⟩,
              mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,fun b hb=>by
                  have hb1:fib b.1 b.2⊆J.biUnion blk :=
                    subset_union_left.trans (Finset.subset_biUnion_of_mem blk hb)
                  have hb2:fib b.2 b.1⊆J.biUnion blk :=
                    subset_union_right.trans (Finset.subset_biUnion_of_mem blk hb)
                  rw[Finset.inter_assoc,Finset.inter_eq_right.mpr hb1,
                    Finset.inter_assoc,Finset.inter_eq_right.mpr hb2]
                  exact hbal b (mem_insert_of_mem hb)⟩⟩)
          (fun l q5 o q6 he=>by
            have s1:=mem_powerset.mp (mem_filter.mp q5).1
            have s2:=mem_powerset.mp (mem_filter.mp q6).1;rw[Finset.biUnion_insert]at s1 s2
            rcases Prod.mk.inj he with⟨e1,e2⟩
            calc l=l∩(blk a∪J.biUnion blk):=(Finset.inter_eq_left.mpr s1).symm
              _ = (l∩blk a)∪(l∩J.biUnion blk):=Finset.inter_union_distrib_left _ _ _
              _ = (o∩blk a)∪(o∩J.biUnion blk):=by rw[e1,e2]
              _ = o∩(blk a∪J.biUnion blk):=(Finset.inter_union_distrib_left _ _ _).symm
              _ = o:=Finset.inter_eq_left.mpr s2)
      have hne_a:a.1≠a.2:=ne_of_lt (mem_filter.mp haU).2
      have hBa:Ba.card≤2^(2*m-1):=cI (disjoint_left.mpr fun g g1 g2=>hne_a
          ((mem_filter.mp g1).2.1.symm.trans (mem_filter.mp g2).2.1))
        (hfib_c a.1 a.2 hne_a) (hfib_c a.2 a.1 hne_a.symm) hm_pos
      have _ := hdJ
      calc _ ≤ Ba.card*BJ.card:=by rw[←card_product];exact hle_p
        _ ≤ 2^(2*m-1)*2^(J.card*(2*m-1)):=Nat.mul_le_mul hBa (ih hJU)
        _ = 2^((insert a J).card*(2*m-1)):=by
            rw[←pow_add,card_insert_of_notMem ha,Nat.add_mul,one_mul,add_comm]
  have huniv:UP.biUnion blk=univ:=Finset.Subset.antisymm (subset_univ _) (fun g _=>by
      rcases lt_or_gt_of_ne (g.injective.ne hz01)with h|h
      · exact mem_biUnion.mpr ⟨(g z0,g z1),mem_filter.mpr ⟨mem_univ _,h⟩,
          Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨(g z1,g z0),mem_filter.mpr ⟨mem_univ _,h⟩,
          Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩)⟩)
  let Bal:=(UP.biUnion blk).powerset.filter (fun V =>
    ∀pq∈UP,(V∩fib pq.1 pq.2).card=(V∩fib pq.2 pq.1).card)
  have hsub_bal:allSimpleURSSets n⊆Bal.erase ∅:=fun V hV=>by
    dsimp only[allSimpleURSSets]at hV
    rcases(mem_filter.mp hV).2 with⟨d9,e9⟩
    refine mem_erase.mpr ⟨nonempty_iff_ne_empty.mp d9,
      mem_filter.mpr ⟨by rw[huniv];exact mem_powerset.mpr (subset_univ V),fun pq _ => ?_⟩⟩
    have he:∀u v,V∩fib u v=V.filter (fun g=>g z0=u∧g z1=v):=fun u v=>by
      ext g;simp only[fib,mem_inter,mem_filter,mem_univ,true_and]
    rw[he,he];exact e9 z0 z1 hz01 pq.1 pq.2
  have hemp:(∅ : Finset (Perm (Fin n)))∈Bal:=mem_filter.mpr
    ⟨Finset.empty_mem_powerset _,fun _ _=>by simp only[Finset.empty_inter]⟩
  have hexp:UP.card*(2*m-1)=n.factorial-n.choose 2:=by
    have h2:UP.card*(2*m)=n.factorial:=by
      have hpf:(univ:Finset (Perm (Fin n))).card=n.factorial:=by
        rw[card_univ,Fintype.card_perm,Fintype.card_fin]
      rw[←hpf,←huniv,card_biUnion hblk_disj,sum_congr rfl (fun pq e8=>by
          have d9:=ne_of_lt (mem_filter.mp e8).2
          rw[card_union_of_disjoint (disjoint_left.mpr fun g g1 g2 =>
              d9 ((mem_filter.mp g1).2.1.symm.trans (mem_filter.mp g2).2.1)),
            hfib_c pq.1 pq.2 d9,hfib_c pq.2 pq.1 d9.symm,←two_mul]),sum_const,smul_eq_mul]
    rw[Nat.mul_sub_left_distrib,h2,mul_one,hUPc]
  have hbal_le:Bal.card≤2^(n.factorial-n.choose 2):=hexp▸hprod_le UP Finset.Subset.rfl
  have hpos:1≤Bal.card:=card_pos.mpr ⟨∅,hemp⟩
  have hlt:(Bal.erase ∅).card<Bal.card:=by rw[card_erase_of_mem hemp];omega
  exact lt_of_le_of_lt (card_le_card hsub_bal) (lt_of_lt_of_le hlt hbal_le)
end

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
  classical
  have hemp_urs:∀n:ℕ,IsSetURS (∅ : Finset (Equiv.Perm (Fin n))):=fun _ _ _ _ _ _ => rfl
  have hlog_of:∀(M c:ℕ),2^M-1≤c→(M:ℝ)*Real.log 2≤Real.log ((c:ℝ)+1):=fun M c hle=>by
    have h1:1≤2^M:=Nat.one_le_two_pow;have hnat:2^M≤c+1:=by omega
    have hreal:((2:ℝ)^M)≤(c:ℝ)+1:=by exact_mod_cast hnat
    rw[←Real.log_pow];exact Real.log_le_log (pow_pos (by norm_num) M) hreal
  refine⟨fun n hn => ?_,fun s hs => ?_,fun n hn he t ht => ?_,cp⟩
  · rcases be hn with⟨F,hFc,hF2,hcell,hdisj⟩
    have hall:2^((n-1).factorial/2)-1≤(allSimpleURSSets n).card:=by
      rw[←hFc];exact bp F hcell hdisj (by omega)
    refine⟨fun t _ ht=>⟨?_,?_⟩,hall,?_⟩
    · have h0:=aN (n:=n) (k₀ := 0) (d:=2) ∅
        (by simp) (hemp_urs n) F hcell hdisj (by omega)
        (M:=(n-1).factorial/2) (t:=t) (by
          rw[Finset.filter_true_of_mem (fun _ _ => Finset.disjoint_empty_right _),hFc]) ht
      simpa only[zero_add] using h0
    · have hpc:((Finset.univ:Finset (Equiv.Perm (Fin n))).powersetCard (2*t*n)).card =
          n.factorial.choose (2*t*n):=by
        rw[Finset.card_powersetCard,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
      rw[←hpc];refine Finset.card_le_card fun S hS => ?_
      dsimp only[simpleURSSets]at hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,(Finset.mem_filter.mp hS).2.1⟩
    · have hfac:n.factorial=2*n*((n-1).factorial/2):=by
        have hn1:n.factorial=n*(n-1).factorial:=by
          rcases n with _|t;· omega
          simp only[Nat.factorial_succ,Nat.add_sub_cancel]
        calc n.factorial=n*(n-1).factorial:=hn1
          _ = n*(F.card*2):=by rw[hF2]
          _ = 2*n*((n-1).factorial/2):=by rw[hFc];ring
      have hmr:(1/(2*(n:ℝ)))*(n.factorial:ℝ)=(((n-1).factorial/2:ℕ):ℝ):=by
        have hnr:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[hfac];push_cast;field_simp [hnr]
      rw[hmr];exact hlog_of _ _ hall
  · rcases cM s with⟨F,hFc,hcell,hdisj⟩
    have hall:2^((2^s-1).factorial)-1≤(allSimpleURSSets (2^s)).card:=by
      rw[←hFc];exact bp F hcell hdisj Nat.one_le_two_pow
    refine⟨fun k _ hk => ?_,hall,?_⟩
    · have hcell':∀C∈F,C.card=1*2^s∧IsSetURS C:=fun C hC=>by
        simpa only[one_mul] using hcell C hC
      have h0:=aN (n:=2^s) (k₀ := 0) (d:=1) ∅ (by simp) (hemp_urs (2^s)) F hcell' hdisj
        (by simpa only[one_mul] using Nat.one_le_two_pow)
        (M:=(2^s-1).factorial) (t:=k) (by
          rw[Finset.filter_true_of_mem (fun _ _ => Finset.disjoint_empty_right _),hFc]) hk
      simpa only[zero_add,one_mul] using h0
    · have hfac:(2^s).factorial=2^s*(2^s-1).factorial:=by
        have h1:1≤2^s:=Nat.one_le_two_pow
        obtain⟨t,ht⟩:∃t,2 ^ s=t+1:=⟨2^s-1,by omega⟩
        rw[ht,Nat.factorial_succ,Nat.add_sub_cancel]
      have hmr:(1/((2^s:ℕ):ℝ))*((2^s).factorial:ℝ)=(((2^s-1).factorial:ℕ):ℝ):=by
        have hnr:((2^s:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos s))
        rw[hfac];push_cast;field_simp [hnr]
      rw[hmr];exact hlog_of _ _ hall
  · rcases cV n hn he with⟨V₀,hVc,hVS⟩
    rcases be (by omega:3≤n)with⟨F,hFc,_,hcell,hdisj⟩
    have hfree:(n-1).factorial/2-(2*n-1)*qbfBinBound n*n ≤
        (F.filter (fun C=>Disjoint C V₀)).card:=by
      have:=bL V₀ F hdisj;rwa[hFc,hVc]at this
    exact aN V₀ hVc hVS F hcell hdisj (by omega) hfree ht

end Arxiv260628315

end
