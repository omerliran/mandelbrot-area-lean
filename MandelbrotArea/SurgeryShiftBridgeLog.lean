module

public import MandelbrotArea.SurgeryShiftBridgeFlow
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A bounded logarithm for ratios with arbitrarily many contacts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public theorem lift (p : Punctures.Core c R r D H) (u : a ∈ closedBall c r)
    (t : 1 ≤ T) (l : AnalyticOnNhd ℂ f (ball c R)) (n : ∀ z ∈ ball c R, f z ≠ 0)
    (h : f a = 1) (v : ∀ z ∈ ball c R, ‖f z‖ ≤ T) :
    ∃ F : ℂ → ℂ, F a = 0 ∧ ContinuousOn F (closedBall c r) ∧
      ∀ z ∈ closedBall c r, f z = exp (F z) ∧ ‖F z‖ ≤ Punctures.cost H 1*T+T := by
  obtain ⟨g,b,_,e⟩ := l.exists_log n
  let F := fun z ↦ g z - g a
  have A : AnalyticOnNhd ℂ F (ball c R) := b.fun_sub analyticOnNhd_const
  have E (z) (x : z ∈ ball c R) : f z = exp (F z) := by
    rw [show F z = g z - g a from rfl,Complex.exp_sub,← e z x,← e a (p.inside u),h,div_one]
  have y := one_pos.trans_le t
  have w : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr y.ne'
  have j (x) (m : x ∈ ball c R) : F x ≠ T ∧ F x ≠ 2*T := by
    have B : Real.exp (F x).re ≤ T := by rw [← Complex.norm_exp,← E x m]; exact v x m
    have L : (F x).re + 1 ≤ Real.exp (F x).re := Real.add_one_le_exp _
    constructor
    · intro z
      rw [z,Complex.ofReal_re] at B L
      linarith only [B,L]
    intro z
    rw [z,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,zero_mul,sub_zero] at B L
    linarith only [B,L,y]
  have o : Omits (fun x ↦ (F x-T)/T) c R := by
    refine ⟨fun x m ↦ ((A _ m).sub analyticAt_const).div analyticAt_const w,
      fun x m ↦ div_ne_zero (sub_ne_zero.mpr (j _ m).1) w,?_⟩
    intro x m q
    exact (j _ m).2 (by linear_combination (div_eq_one_iff_eq w).mp q)
  have J : F a = 0 := sub_self _
  have b' : ‖(T:ℂ)‖ = T := by rw [Complex.norm_real,Real.norm_of_nonneg y.le]
  refine ⟨F,J,A.continuousOn.mono (fun _ m ↦ p.inside m),fun z m ↦ ⟨E _ (p.inside m),?_⟩⟩
  have K := p.apply u m o le_rfl (by rw [J,zero_sub,norm_div,norm_neg,b',div_self y.ne'])
  rw [norm_div,b',div_le_iff₀ y] at K
  exact (norm_le_norm_sub_add (F z) (T:ℂ)).trans (by rw [b']; exact add_le_add_left K _)

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
