module

public import MandelbrotArea.SurgeryFlowRadius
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
# Normalized attracting-phase charts with cubic slack
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public structure Model (c p : ℂ) (n : ℕ) (U W : Set ℂ) (φ ψ f : ℂ → ℂ) (w : ℂ) : Prop
    extends Horizon.Model c p n U W φ ψ f w where
  half : 1/2 ≤ ‖mulAt c p (n+1)‖
  slight : 1 - gain f (w^2) ≤ (1-‖mulAt c p (n+1)‖)^3/256

public lemma fixed_gain (d : Horizon.Model c p n U W φ ψ f w) :
    gain f (w^2) = ‖deriv f (w^2)‖ * (1+‖w‖^2) := by
  rw [gain,d.marked,div_eq_iff (positive (mem_ball_zero_iff.mp d.inside)).ne',
    room,room,norm_pow]
  ring

public lemma model (a : ReturnJet.Phase c p n) (l : 1/2 ≤ ‖mulAt c p (n+1)‖) :
    ∃ U W φ ψ f w, Model c p n U W φ ψ f w := by
  let τ := 1-‖mulAt c p (n+1)‖
  have h := a.multiplier_lt
  have v : 0 < τ := sub_pos.mpr h
  have y : τ ≤ 1 := sub_le_self _ (norm_nonneg _)
  have e : τ^3/256 ≤ Horizon.slack τ := by
    unfold Horizon.slack
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one v.le y (by decide)) (by norm_num)
  have j : (1+τ^3/256)*‖mulAt c p (n+1)‖ < 1 := by
    have p := (Horizon.slight v y).2.1
    have b := mul_le_of_le_one_right (show 0 ≤ τ^3/256 by positivity) h.le
    dsimp [τ] at *
    linarith only [p,b,e,h]
  obtain ⟨U,W,φ,ψ,w,b,t⟩ := a.almost (lt_add_of_pos_right (1:ℝ)
    (show 0 < τ^3/256 by positivity)) j
  obtain ⟨f,o,m,r,k⟩ := b.transition
  have u : Horizon.Model c p n U W φ ψ f w :=
    ⟨b,o,m,r,k,t.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_right e 1) (norm_nonneg _)) (by positivity)),
      h,by linarith only [l]⟩
  refine ⟨U,W,φ,ψ,f,w,u,l,?_⟩
  have q : 1 ≤ (1+τ^3/256)*(‖deriv f (w^2)‖*(1+‖w‖^2)) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*‖w‖ by linarith only [u.lower_w])
    linarith only [t,congrArg (fun a ↦ (1+τ^3/256)*a*(1+‖w‖^2)) u.tangent]
  rw [fixed_gain u]
  change 1-_ ≤ τ^3/256
  linarith only [q,mul_le_mul_of_nonneg_left u.pick (by positivity : 0 ≤ τ^3/256)]

end Flow

end
end MandelbrotArea.Periods.Surgery
