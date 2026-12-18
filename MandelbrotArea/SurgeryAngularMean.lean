module

public import MandelbrotArea.SurgeryAngularCell
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A sparse neighborhood forces a negative weighted mean
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Angular

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd Energy

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}

variable {N : ℕ}


@[expose] public def mean (c : ℂ) (n : ℕ) (D : ℝ) (J : Finset (↑components))
    (N : ℕ) (x : ℂ) :=
  ∑ H ∈ J, (times n H:ℂ) * test N (x*coordinate c D H)

public lemma bound (s : c ∉ attracting) (v : J ⊆ Circuit.near c n D)
    (w : ‖x‖ = 1) (j : 0 < N) :
    (mean c n D J N x).re ≤ -(3*N/8:ℝ) * Layer.mass n J +
      (N:ℝ)^2 / 16 * radial c n D J + 2*(N:ℝ)^2 * cellMass c n D J N x := by
  rw [mean,Complex.re_sum,Layer.mass,radial,cellMass,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H h
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [mul_le_mul_of_nonneg_left (estimate s (Circuit.mem_near.mp (v h)).2 w j)
    (times_nonneg n H)]

public lemma negative (s : c ∉ attracting) (v : J ⊆ Circuit.near c n D)
    (w : ‖x‖ = 1) (j : 0 < N)
    (k : N * radial c n D J ≤ Layer.mass n J)
    (h : 32*N*cellMass c n D J N x ≤ Layer.mass n J) :
    (N:ℝ) * Layer.mass n J / 4 ≤ ‖mean c n D J N x‖ := by
  have u := bound s v w j
  have y := (neg_le_abs (mean c n D J N x).re).trans (Complex.abs_re_le_norm _)
  linarith only [u,y,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N)]

public lemma expand (c : ℂ) (n : ℕ) (D : ℝ) (J : Finset (↑components)) (N : ℕ) (x : ℂ) :
    mean c n D J N x =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k+1),
        x^(i+1) * Energy.moment J (times n) (coordinate c D) (i+1) := by
  simp only [mean,test,Finset.mul_sum,mul_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Energy.moment,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

end Angular

end
end MandelbrotArea.Periods.Surgery
