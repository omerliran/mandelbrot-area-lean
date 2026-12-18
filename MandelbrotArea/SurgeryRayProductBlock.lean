module

public import MandelbrotArea.SurgeryRayProductSegment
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
# Comparing local products at the retained point and the center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public lemma product (h : ∀ G ∈ I, period G ≤ 4*period H)
    (l : total c m d I ≤ A) :
    ‖Cluster.block c m I (central H).val‖ ≤
      Real.exp (8*t/d * A) * ‖Cluster.block c m I x‖ := by
  have p := u.pos
  have q := u.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 8*t/d))) (norm_nonneg _))
  rw [Cluster.block,Cluster.block,norm_prod,norm_prod,total,Finset.mul_sum,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun G a ↦ u.factor (h G a) m)

public lemma reciprocal_product (h : ∀ G ∈ I, period G ≤ 4*period H)
    (l : total c m d I ≤ A) :
    1 ≤ Real.exp (2*Real.log (d/t) * A) * ‖Cluster.block c m I x‖ := by
  have p := Real.log_nonneg ((one_le_div u.pos).mpr u.small)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*Real.log (d/t)))) (norm_nonneg _))
  rw [Cluster.block,norm_prod,total,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
  rw [← Finset.prod_const_one (s:=I) (M:=ℝ)]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun G a ↦ u.inverse (h G a) m)

public lemma upper (w : total c (4*period H) d (Layer.disk c (4*period H) R) ≤ A) :
    ‖Crowd.outside c (4*period H) (4*period H) (8*R) x‖ ≤
      10^34 * Real.exp (2*Real.log (d/t) * A) := by
  have h := u.reciprocal_product (fun G a ↦ (Circuit.mem_near.mp a).1) w
  have b := u.bound
  rw [Crowd.split u.outside le_rfl (8*R),norm_mul] at b
  let F := Crowd.outside c (4*period H) (4*period H) (8*R)
  have k := mul_le_mul_of_nonneg_right h (norm_nonneg (F x))
  rw [one_mul,mul_assoc] at k
  rw [mul_comm ((10:ℝ)^34)]
  exact k.trans (mul_le_mul_of_nonneg_left b (by positivity))

public lemma lower
    (w : total c (4*period H) d (Layer.disk c (4*period H) R) ≤ A) :
    ‖Cluster.block c (4*period H) ((Layer.disk c (4*period H) R).erase H) (central H).val‖ ≤
      Real.exp (8*t/d * A) *
        ‖Cluster.block c (4*period H) ((Layer.disk c (4*period H) R).erase H) x‖ := by
  refine u.product (fun G a ↦ (Circuit.mem_near.mp (Finset.mem_of_mem_erase a)).1) ?_
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun G _ _ ↦ charge_nonneg c _ u.positive.le G)) w

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
