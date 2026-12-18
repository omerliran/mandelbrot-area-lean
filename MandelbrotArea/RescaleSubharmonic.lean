module

public import MandelbrotArea.RescaleTangent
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# A logarithmic score cannot peak below the derivative threshold
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

public lemma local_log (a : AnalyticAt ℂ g x) (b : g x ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧ ∀ᶠ z in 𝓝 x, (h z).re = Real.log ‖g z‖ := by
  obtain ⟨δ,p,k⟩ := eventually_nhds_iff_ball.mp
    (a.eventually_analyticAt.and (a.continuousAt.eventually_ne b))
  obtain ⟨h,y,_,u⟩ := AnalyticOnNhd.exists_log (f:=g) (c:=x) (r:=δ)
    (fun _ t ↦ (k _ t).1) (fun _ t ↦ (k _ t).2)
  refine ⟨h,y _ (mem_ball_self p),?_⟩
  filter_upwards [ball_mem_nhds x p] with z t
  rw [u _ t,Complex.norm_exp,Real.log_exp]

@[expose] public def score (f g : ℂ → ℂ) (c : ℂ) (H : ℝ) (z : ℂ) :=
  -Real.log ‖deriv f z‖ - H * Real.log ‖g z‖ + dist z c^2 - ‖f z‖^2

public lemma interior (a : AnalyticAt ℂ f x) (b : ‖deriv f x‖ < 1)
    (u : deriv f x ≠ 0) (d : AnalyticAt ℂ g x) (p : g x ≠ 0) :
    ¬ IsLocalMax (score f g c H) x := by
  obtain ⟨F,t,y⟩ := local_log a.deriv u
  obtain ⟨G,q,w⟩ := local_log d p
  intro j
  have l : AnalyticAt ℂ (fun z ↦ - F z - H*G z) x :=
    t.neg.sub (analyticAt_const.mul q)
  apply strict (c:=c) a b l
  filter_upwards [y,w,j] with z v r e
  simp only [Complex.sub_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,v,r,y.self_of_nhds,w.self_of_nhds]
  exact e

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
