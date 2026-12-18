module

public import MandelbrotArea.RescaleSignedLanding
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
# A signed moment condition on an arbitrary finite prefix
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

/-- A uniform bound on the signed linear terms and an absolute
bound on the sum of squared increments. The last increment is
excluded from both tests. -/
public structure Budget (c : ℂ) (m : ℕ) (T : ℝ) : Prop where
  pos : 0 < T
  moments : ∀ i ≤ m, ‖signedMoment c 1 i‖ ≤ T
  squares : 4*energy c m ≤ T^2

namespace Budget
variable (budget : Budget c m T)
include budget

public lemma prior (h : i ≤ m) : Budget c i T :=
  ⟨budget.pos,fun _ e ↦ budget.moments _ (e.trans h),
    (mul_le_mul_of_nonneg_left (energy_le c h) (by norm_num : (0:ℝ) ≤ 4)).trans budget.squares⟩

public lemma weight (h : i < m) : 2*‖weightAt c i‖ ≤ T := by
  apply le_of_sq_le_sq _ budget.pos.le
  have w := (budget.prior h).squares
  rw [energy_step] at w
  linarith only [w,energy_nonneg c i]

public lemma small (p : 4*T ≤ ‖ξ‖) : 16*energy c m ≤ (‖ξ‖/2)^2 := by
  have t := budget.pos
  linarith only [budget.squares,pow_le_pow_left₀ (by positivity) p 2]

public lemma avoid (p : 4*T ≤ ‖ξ‖) : Avoid c ξ m (‖ξ‖/2) := by
  have u := budget.pos
  refine ⟨by linarith only [p,u],by linarith only [budget.small p,energy_nonneg c m],?_⟩
  intro i h
  have b := (norm_sub_le (signedMoment c 1 i) (weightAt c i))
  have v := norm_sub_norm_le ξ (foldSite c i)
  unfold foldSite at v ⊢
  linarith only [v,b,budget.moments i h.le,budget.weight h,p,u]

public theorem control (p : 4*T ≤ ‖ξ‖) :
    ‖slope c ξ m - ξ‖ ≤ ‖ξ‖/2 := by
  have x := budget.pos
  have y : 0 < ‖ξ‖/2 := by linarith only [p,x]
  have e : ‖slope c ξ m - (ξ-signedMoment c 1 m)‖ ≤ ‖ξ‖/4 := by
    apply le_of_mul_le_mul_left _ y
    linarith only [(budget.avoid p).estimate,budget.small p,energy_nonneg c m]
  have t := norm_sub_le (slope c ξ m - (ξ-signedMoment c 1 m)) (signedMoment c 1 m)
  rw [show slope c ξ m - (ξ-signedMoment c 1 m) - signedMoment c 1 m =
    slope c ξ m - ξ by ring] at t
  linarith only [p,e,t,budget.moments m le_rfl]

public lemma lower (p : 4*T ≤ ‖ξ‖) : ‖ξ‖ ≤ 2*‖slope c ξ m‖ := by
  have v := norm_sub_norm_le ξ (slope c ξ m)
  rw [norm_sub_rev] at v
  linarith only [v,budget.control p]

public lemma upper (p : 4*T ≤ ‖ξ‖) : ‖slope c ξ m‖ ≤ 2*‖ξ‖ := by
  linarith only [budget.control p,norm_sub_norm_le (slope c ξ m) ξ,norm_nonneg ξ]

public theorem only_last (s : c ∉ attracting) (h : j ≤ m)
    (r : ξ*z^2 = 1) (e : (quad c)^[j+1] z = 0) (p : 4*T ≤ ‖ξ‖) : j = m := by
  by_contra n
  have k := lt_of_le_of_ne h n
  have t := (budget.prior h).lower p
  rw [landing s r ((budget.prior h).avoid p).ne e,norm_neg,norm_mul,Complex.norm_two] at t
  linarith only [budget.pos,budget.weight k,p,t]

end Budget

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
