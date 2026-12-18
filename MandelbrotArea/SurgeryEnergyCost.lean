module

public import MandelbrotArea.SurgeryEnergyContact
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
# Separating the total radial and incomplete-period costs from angular moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


@[expose] public def radial (c : ℂ) (n : ℕ) (D : ℝ) (J : Finset (↑components)) :=
  ∑ G ∈ J, times n G * Real.log (D / dist c (central G).val)

@[expose] public def costSum (c : ℂ) (C : ℝ) (n : ℕ) (R D : ℝ) (J : Finset (↑components)) :=
  ∑ H ∈ J, times n H * (overhead c C n R (dist c (central H).val) J +
    surcharge n H J + radial c n D J)

public lemma bias_bound (p : 0 < ε) (q : ε ≤ 1/2) :
    -(Real.log (1-ε))/2 ≤ ε := by
  have y : 0 < 1-ε := by linarith only [q]
  have u := Real.log_le_sub_one_of_pos (inv_pos.mpr y)
  rw [Real.log_inv] at u
  have z : (1-ε)⁻¹ ≤ 1+2*ε := by
    rw [inv_eq_one_div,div_le_iff₀ y]
    linarith only [mul_le_mul_of_nonneg_left q p.le]
  linarith only [u,z]

public lemma bias_sum (s : c ∉ attracting) (p : 0 < ε) (q : ε ≤ 1/2)
    (v : J ⊆ Circuit.near c n D) (H : ↑components) :
    ∑ G ∈ J.erase H, times n G * bias c D (1-ε) G ≤ radial c n D J + ε * Layer.mass n J := by
  have t : 0 < 1-ε := by linarith only [q]
  have z : 1-ε < 1 := by linarith only [p]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset H J) (fun G b _ ↦
    mul_nonneg (times_nonneg n G) (bias_nonneg s t z (Circuit.mem_near.mp (v b)).2)))
  rw [radial,Layer.mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  rw [bias]
  linarith only [mul_le_mul_of_nonneg_left (bias_bound p q) (times_nonneg n G)]

public lemma price_bound (s : c ∉ attracting) (p : 0 < ε) (q : ε ≤ 1/2)
    (v : J ⊆ Circuit.near c n D) (w : H ∈ J) :
    price c C n R D (1-ε) J H - (-Real.log ε) * times n H ≤
      overhead c C n R (dist c (central H).val) J +
        surcharge n H J + radial c n D J + ε * Layer.mass n J := by
  have t := (Circuit.mem_near.mp (v w)).2
  have k := diagonal (by linarith only [q] : 0 ≤ 1-ε) (by linarith only [p])
    (unit ((center_dist_pos s H).trans_le t) t)
  rw [sub_sub_cancel] at k
  rw [price]
  linarith only [bias_sum s p q v H,mul_le_mul_of_nonneg_left k (times_nonneg n H)]

end Energy

end
end MandelbrotArea.Periods.Surgery
