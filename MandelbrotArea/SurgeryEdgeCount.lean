module

public import MandelbrotArea.SurgeryEdgeChain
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
# A center count in the conformal radius on the parameter plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Edge

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public theorem count (h : (4*10^14)^m * period H ≤ n) :
    m+1 ≤ (Circuit.near (central H).val n (2*radius H)).card := by
  obtain ⟨F,_,k,y⟩ := chain H
  let I := Finset.range (m+1)
  have v : I.image F ⊆ Circuit.near (central H).val n (2*radius H) := by
    intro G w
    obtain ⟨j,p,rfl⟩ := Finset.mem_image.mp w
    have z := Nat.le_of_lt_succ (Finset.mem_range.mp p)
    have b := Nat.pow_le_pow_right (by norm_num : 0 < 4*10^14) z
    exact Circuit.mem_near.mpr ⟨(y j).2.1.trans ((Nat.mul_le_mul_right _ b).trans h),
      by linarith only [(y j).2.2,pos (F j)]⟩
  simpa only [Finset.card_image_of_injective _ k,I,Finset.card_range] using
    Finset.card_le_card v

public theorem packet (s : c ∉ attracting) (m₀ : 0 ≤ M) (h : period H ≤ n)
    (v : dist c (central H).val ≤ R)
    (b : 4*Real.exp (2*M) ≤ dist c (central H).val * jac H) :
    Layer.Packet c H (Layer.disk c n R) (Circuit.near (central H).val n (2*radius H)) M := by
  have l := Real.one_le_exp (show 0 ≤ 2*M by positivity)
  have p := pos H
  have r := center_dist_pos s H
  have t : 4 * radius H * Real.exp (2*M) ≤ dist c (central H).val := by
    apply le_of_mul_le_mul_right _ (jac_pos H)
    linarith only [b,mul_le_mul_of_nonneg_right (scales H).2 (Real.exp_pos (2*M)).le]
  have a : 4 * radius H ≤ dist c (central H).val := by
    linarith only [t,mul_le_mul_of_nonneg_left l p.le]
  refine ⟨Circuit.mem_near.mpr ⟨h,by rw [dist_self]; positivity⟩,?_,?_⟩
  · intro G g
    obtain ⟨j,d⟩ := Circuit.mem_near.mp g
    exact Circuit.mem_near.mpr ⟨j,by
      linarith only [v,a,r,d,dist_triangle c (central H).val (central G).val]⟩
  intro G g
  have d := (Circuit.mem_near.mp g).2
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  linarith only [t,a,d,mul_le_mul_of_nonneg_left d (Real.exp_pos (2*M)).le,
    dist_triangle c (central G).val (central H).val,dist_comm (central H).val (central G).val]

end Edge

end
end MandelbrotArea.Periods.Surgery
