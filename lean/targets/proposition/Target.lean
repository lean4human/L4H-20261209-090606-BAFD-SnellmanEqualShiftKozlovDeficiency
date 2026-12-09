import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

open scoped BigOperators Pointwise Polynomial

/-- A downset on `Fin n` containing the empty face and every vertex. -/
def snellmanIsProper {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  (∀ ⦃s t : Finset (Fin n)⦄, s ∈ D → t ⊆ s → t ∈ D) ∧
    ∅ ∈ D ∧ ∀ i : Fin n, {i} ∈ D

/-- Coordinate `k` counts faces with `k` vertices. -/
def snellmanFVector {n : ℕ} (D : Finset (Finset (Fin n))) : Fin (n + 1) → ℕ :=
  fun k => (D.filter fun s => s.card = k.val).card

/-- The set `S_n` of proper f-vectors. -/
def snellmanVectors (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  snellmanFVector '' {D | snellmanIsProper D}

/-- The distinct sums of `r` proper f-vectors, with repetitions allowed among the summands. -/
def snellmanProperSumset (n r : ℕ) : Set (Fin (n + 1) → ℕ) :=
  (fun s : Fin r → (Fin (n + 1) → ℕ) => fun k => ∑ i, s i k) ''
    {s | ∀ i, s i ∈ snellmanVectors n}

/-- The real convex hull of the proper f-vectors. -/
def snellmanKozlovSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ ((fun v : Fin (n + 1) → ℕ => fun k => (v k : ℝ)) '' snellmanVectors n)

/-- Integer vectors in the real dilation by `r`. -/
def snellmanDilateLattice (n r : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {z | (fun k => (z k : ℝ)) ∈ (r : ℝ) • snellmanKozlovSimplex n}

/-- Snellman, arXiv:2611.26110v1, §10 item 2, final question. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (A L : ℚ[X]),
    (∀ r : ℕ, 0 < r → A.eval (r : ℚ) = ((snellmanProperSumset n r).ncard : ℚ)) →
    (∀ r : ℕ, 0 < r → L.eval (r : ℚ) = ((snellmanDilateLattice n r).ncard : ℚ)) →
    Polynomial.X * (Polynomial.X + 1) ∣ L - A
