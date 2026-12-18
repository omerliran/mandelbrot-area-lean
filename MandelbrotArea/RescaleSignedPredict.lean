module

public import MandelbrotArea.RescaleSignedControl
public import MandelbrotArea.SmallChange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Constructing an actual preimage from an isolated prediction
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

public lemma regular (s : c ∉ attracting) (j : ℕ) : dyn c j ≠ 0 := by
  induction j with
  | zero => simp [dyn,orbit]
  | succ j ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (LocalSize.no_zero s j)) ih

public lemma analytic (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0) :
    AnalyticAt ℂ (fun u ↦ slope c u j) ξ := by
  induction j with
  | zero => exact analyticAt_id
  | succ j ih =>
    have h := ih (fun i e ↦ p i (by omega))
    simp only [slope]
    exact (h.fun_pow 2).div (h.add analyticAt_const) (p j (Nat.lt_succ_self _))

public theorem realize (s : c ∉ attracting)
    (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0)
    (h : slope c ξ j + 2*weightAt c j = 0) :
    ∃ z : ℂ, ξ*z^2 = 1 ∧ (quad c)^[j+1] z = 0 := by
  have t := regular s j
  have w := LocalSize.no_zero s j
  have y : slope c ξ j ≠ 0 := by
    rw [eq_neg_of_add_eq_zero_left h,weightAt]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num)
      (div_ne_zero t (mul_ne_zero (by norm_num) w)))
  have g : ξ ≠ 0 := by
    intro u
    have v (i : ℕ) : slope c ξ i = 0 := by
      induction i with
      | zero => exact u
      | succ i ih => simp [slope,ih]
    exact y (v j)
  obtain ⟨z,q⟩ := IsAlgClosed.exists_pow_nat_eq ξ⁻¹ (by decide : 0 < (2:ℕ))
  have b : ξ*z^2 = 1 := by rw [q,mul_inv_cancel₀ g]
  have e := displacement s b p
  refine ⟨z,b,?_⟩
  apply (mul_eq_zero.mp (show slope c ξ j * (quad c)^[j+1] z = 0 from ?_)).resolve_left y
  rw [weightAt] at h
  field_simp at h
  linear_combination e + h

/-- Separation is required only between the terminal prediction
and the earlier fold locations. -/
public structure Isolated (c : ℂ) (j : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  small : 8*energy c j ≤ d^2
  far : ∀ i < j, 2*d ≤ ‖zeroSite c j-foldSite c i‖

namespace Isolated
variable (iso : Isolated c j d)
include iso

public lemma avoid (e : ‖x‖ ≤ d) : Avoid c (zeroSite c j+x) j d := by
  refine ⟨iso.pos,by linarith only [iso.small,energy_nonneg c j],fun i h ↦ ?_⟩
  have a := norm_sub_norm_le (zeroSite c j-foldSite c i) (-x)
  rw [norm_neg,sub_neg_eq_add,sub_add_eq_add_sub] at a
  linarith only [e,iso.far _ h,a]

public lemma small_map : Rigidity.Moving.Small d
    (fun x ↦ slope c (zeroSite c j+x) j + 2*weightAt c j) := by
  refine ⟨iso.pos,?_,?_⟩
  · intro x l
    have a := iso.avoid (mem_ball_zero_iff.mp l).le
    exact ((analytic a.ne).comp (f:=fun x ↦ zeroSite c j+x) (analyticAt_const.add
      analyticAt_id)).add analyticAt_const
  intro x l
  have a := iso.avoid (mem_ball_zero_iff.mp l).le
  have v := a.estimate
  rw [show zeroSite c j + x - signedMoment c 1 j = x - 2*weightAt c j by
    unfold zeroSite;ring] at v
  rw [norm_sub_rev,add_sub_assoc]
  apply le_of_mul_le_mul_left _ iso.pos
  rw [show slope c (zeroSite c j+x) j+(2*weightAt c j-x) =
    slope c (zeroSite c j+x) j - (x-2*weightAt c j) by ring]
  linarith only [v,iso.small]

public theorem predict (s : c ∉ attracting) :
    ∃ (ξ z : ℂ), ξ*z^2 = 1 ∧ (quad c)^[j+1] z = 0 ∧
      ‖ξ-zeroSite c j‖ ≤ d/4 ∧ d*‖ξ-zeroSite c j‖ ≤ 2*energy c j ∧ Avoid c ξ j d := by
  obtain ⟨x,b,e⟩ := iso.small_map.zero
  have a := iso.avoid (show ‖x‖ ≤ d by linarith only [b,iso.pos])
  obtain ⟨z,t,u⟩ := realize s a.ne e
  exact ⟨_,z,t,u,by simpa using b,a.at_zero s t u,a⟩

end Isolated

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
