module

public import MandelbrotArea.SurgeryFringeCoverage
public import MandelbrotArea.MovingZeros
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
# Normalized attracting phase near a prescribed multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


@[expose] public def slack (τ : ℝ) := τ^2 / 256

public lemma slight (a : 0 < τ) (b : τ ≤ 1) :
    0 < slack τ ∧ slack τ ≤ τ/2 ∧ slack τ ≤ 1/2 := by
  unfold slack
  have u : τ^2 ≤ τ := by linarith only [mul_nonneg a.le (sub_nonneg.mpr b)]
  exact ⟨by positivity,by linarith,by linarith⟩

public structure Model (c p : ℂ) (n : ℕ) (U W : Set ℂ) (φ ψ f : ℂ → ℂ) (w : ℂ) : Prop
    extends ReturnJet.Pull c p n U W φ ψ w where
  analytic : AnalyticOnNhd ℂ f Renorm.disk
  maps : MapsTo f Renorm.disk Renorm.disk
  marked : f (w^2) = w
  lifts : ∀ z ∈ Renorm.disk, φ (f z) = ψ z
  upper : 2*‖w‖ ≤ (1+slack (1-‖mulAt c p (n+1)‖))*‖mulAt c p (n+1)‖*(1+‖w‖^2)
  unit : ‖mulAt c p (n+1)‖ < 1
  lower : 1/32 ≤ ‖mulAt c p (n+1)‖

public theorem model (a : ReturnJet.Phase c p n) (l : 1/32 ≤ ‖mulAt c p (n+1)‖) :
    ∃ U W φ ψ f w, Model c p n U W φ ψ f w := by
  have e := a.multiplier_lt
  obtain ⟨h,u,_⟩ := slight (sub_pos.mpr e) (sub_le_self 1 (norm_nonneg _))
  have y := mul_le_of_le_one_right h.le e.le
  obtain ⟨U,W,φ,ψ,w,b,t⟩ := a.almost (lt_add_of_pos_right (1:ℝ) h)
    (by linarith only [e,u,y])
  obtain ⟨f,d,m,j,g⟩ := b.transition
  exact ⟨U,W,φ,ψ,f,w,b,d,m,j,g,t,e,l⟩

namespace Model

variable (e₀ : Model c p n U W φ ψ f w)
include e₀

public lemma tangent : 2*‖w‖*‖deriv f (w^2)‖ = ‖mulAt c p (n+1)‖ := by
  have m : φ ∘ f =ᶠ[𝓝 (w^2)] ψ := by
    filter_upwards [isOpen_ball.eventually_mem (disk_square e₀.inside)] with z hz
    exact e₀.lifts z hz
  have d := m.deriv_eq
  rw [deriv_comp _ (e₀.source.analytic _ (e₀.maps (disk_square e₀.inside))).differentiableAt
    (e₀.analytic _ (disk_square e₀.inside)).differentiableAt,e₀.marked] at d
  have e := e₀.toPull.tangent
  rw [← d] at e
  have t : 2*w*deriv f (w^2) = mulAt c p (n+1) := by
    apply mul_right_cancel₀
      (e₀.source.bij.injOn.deriv_ne_zero isOpen_ball e₀.inside (e₀.source.analytic _ e₀.inside))
    rw [e]
    ring
  simpa only [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] using congrArg norm t

end Model

end Horizon

end
end MandelbrotArea.Periods.Surgery
