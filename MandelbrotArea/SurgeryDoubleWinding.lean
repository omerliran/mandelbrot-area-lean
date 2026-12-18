module

public import MandelbrotArea.SurgeryDoublePeriod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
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
# A logarithmic annulus cannot support a nonintegral return slope
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public theorem winding (s : Step A T α)
    (a : AnalyticOnNhd ℂ f (ball 0 (T/4)))
    (u : ∀ z ∈ ball (0:ℂ) (T/4), f z ≠ 0)
    (w : ∀ z ∈ ball (0:ℂ) (T/4), f z ≠ 1)
    (e : f turn = f 0) (d : deriv f 0 = f 0 * v)
    (b : |Real.log ‖f 0‖| ≤ A) :
    ∃ n : ℤ, ‖(n:ℂ)-v‖ < α/2 := by
  obtain ⟨g,r,_,j⟩ := a.exists_log u
  have h : 0 < T/4 := by linarith only [s.large]
  have m := mem_ball_self (x:=(0:ℂ)) h
  have k : turn ∈ ball (0:ℂ) (T/4) := by
    rw [mem_ball_zero_iff,turn_norm]
    linarith only [Real.pi_lt_four,s.large]
  have M := j 0 m
  have J : Complex.exp (g turn) = Complex.exp (g 0) := by rw [← M,← j _ k,e]
  have c : deriv g 0 = v := by
    have o : f =ᶠ[𝓝 0] Complex.exp ∘ g := by
      filter_upwards [ball_mem_nhds 0 h] with z l using j z l
    have q := o.deriv_eq
    rw [d,((Complex.hasDerivAt_exp _).comp _ (r _ m).differentiableAt.hasDerivAt).deriv,
      ← M] at q
    exact mul_left_cancel₀ (u 0 m) q.symm
  rw [M,Complex.norm_exp,Real.log_exp] at b
  have Q (z) (l : z ∈ ball (0:ℂ) (safe (T/4))) : ‖g z-g 0‖ ≤ A := by
    have y := slow r h (fun z p ↦ by rw [← j _ p]; exact w _ p) l
    linarith only [y,b,s.one]
  have p : 16 < safe (T/4) := by unfold safe; linarith only [s.large]
  obtain ⟨n,E⟩ := near_integer (r.mono (safe_sub h)) p (one_pos.trans_le s.one) Q J
  rw [c] at E
  exact ⟨n,E.trans_lt s.error⟩

@[expose] public def arc (p y t : ℂ) := y + (p-y)*Complex.exp t

public lemma arc_zero (p y : ℂ) : arc p y 0 = p := by
  rw [arc,Complex.exp_zero,mul_one,add_sub_cancel]

public lemma arc_turn (p y : ℂ) : arc p y turn = p := by
  rw [arc,turn,Complex.exp_two_pi_mul_I,mul_one,add_sub_cancel]

public lemma arc_deriv (p y : ℂ) : HasDerivAt (arc p y) (p-y) 0 := by
  have h := (((Complex.hasDerivAt_exp 0).const_mul (p-y)).const_add y)
  rw [Complex.exp_zero,mul_one] at h
  exact h

end Double

end
end MandelbrotArea.Periods.Surgery
