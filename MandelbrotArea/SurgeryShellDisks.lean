module

public import MandelbrotArea.SurgeryShellEstimate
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
# Resolving the whole exposed layer at a single radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Eligible
variable (u₀ : Eligible c n H d)
include u₀

public lemma distance : reach n H ≤ dist c (central H).val := by
  obtain ⟨x,h,-⟩ := u₀.disk (chosen u₀.period_bound).1 le_rfl
  linarith only [h,dist_nonneg (x:=c) (y:=x)]

public theorem common (p : 0 < s) (l : 1 ≤ C) (m : Low c C n)
    (y : 10^66*Prefix.burden c n C (2*d)*s ≤ (times n H)^2*d) :
    2*s ≤ d ∧ ∃ x : ℂ, dist c x = d-s ∧ ball x (s/2) ⊆ H.val := by
  have q := one_pos.trans_le (burden_one c n (2*d) l)
  have w : 4*s ≤ reach n H := by
    apply le_of_mul_le_mul_left _ q
    rw [reach]
    linarith only [y,mul_le_mul_of_nonneg_left (u₀.estimate l m) (times_nonneg n H),mul_pos q p]
  have v : dist c (central H).val-d ≤ reach n H/2 := by
    rw [reach]
    linarith only [u₀.depth,Edge.pos H,mul_le_mul_of_nonneg_right u₀.old (Edge.pos H).le]
  have g := u₀.closest
  have h : 2*s ≤ d := by
    linarith only [w,v,u₀.distance]
  obtain ⟨x,t,b⟩ := u₀.disk (by linarith only [p,g] :
      0 < dist c (central H).val-d+s) (by linarith only [p,v,w])
  refine ⟨h,x,by linarith only [t],(ball_subset_ball ?_).trans b⟩
  linarith only [g,p]

end Eligible

end Shell

end
end MandelbrotArea.Periods.Surgery
