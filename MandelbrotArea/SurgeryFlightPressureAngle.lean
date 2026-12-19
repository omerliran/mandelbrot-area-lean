module

public import MandelbrotArea.SurgeryFlightInteriorUniform
public import MandelbrotArea.RimReturnGapPowerDiaField
public import MandelbrotArea.QuadTaylorExclude
public import MandelbrotArea.QuadHighCoverage
public import MandelbrotArea.PerturbNormal
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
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
# Analytic proportionality forced by zero transport deficit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}

public lemma direction (p : x ≠ 0) (e : deficit x y = 0) : (y/x).im = 0 := by
  have v := norm_pos_iff.mpr p
  have f : ‖x+(y-x)‖ = ‖x‖+‖y-x‖ := by
    rw [add_sub_cancel]
    unfold deficit at e
    linarith only [e]
  have m := norm_add_eq_iff_real.mp f
  rw [Complex.real_smul,Complex.real_smul] at m
  have h : y/x = ((‖y-x‖:ℂ)+(‖x‖:ℂ))/(‖x‖:ℂ) := by
    rw [div_eq_div_iff p (Complex.ofReal_ne_zero.mpr v.ne')]
    linear_combination -m
  rw [h,← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_im]

public lemma add (a : deficit x y = 0) (b : deficit z y = 0) :
    deficit (x+z) (2*y) = 0 := by
  apply le_antisymm _ (Flight.nonnegative _ _)
  have t := norm_add_le (y-x) (y-z)
  rw [show y-x+(y-z) = 2*y-(x+z) by ring] at t
  unfold deficit at *
  rw [norm_mul,Complex.norm_two]
  linarith only [a,b,t,norm_add_le x z]

public lemma sum_ne (a : deficit x y = 0) (b : deficit z y = 0) (p : x ≠ 0) :
    x+z ≠ 0 := by
  intro h
  have t := norm_add_le (y-x) (y-z)
  rw [show y-x+(y-z) = 2*y-(x+z) by ring,h,sub_zero,norm_mul,Complex.norm_two] at t
  unfold deficit at *
  linarith only [a,b,t,norm_nonneg z,norm_pos_iff.mpr p]

public lemma proportional (b : IsPreconnected D) (u : IsOpen V₀) (s : V₀ ⊆ D)
    (f : AnalyticOnNhd ℂ F D) (g : AnalyticOnNhd ℂ G D)
    (w : ∃ z ∈ V₀, F z ≠ 0) (a : ∀ z ∈ V₀, deficit (F z) (G z) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ D, G z = c*F z := by
  obtain ⟨z,m,l⟩ := w
  have y : V₀ ∩ {x | F x ≠ 0} ∈ 𝓝 z :=
    inter_mem (u.mem_nhds m) ((f z (s m)).continuousAt.eventually_ne l)
  obtain ⟨r,t,h⟩ := Metric.mem_nhds_iff.mp y
  have H : AnalyticOnNhd ℂ (fun x ↦ G x/F x) (ball z r) := by
    intro x q
    exact (g x (s (h q).1)).div (f x (s (h q).1)) (h q).2
  obtain ⟨c,k⟩ := H.eq_const_of_im_eq_const
    (fun x q ↦ direction (h q).2 (a x (h q).1)) isOpen_ball
    ((convex_ball z r).isConnected (nonempty_ball.mpr t))
  have j (x) (q : x ∈ ball z r) : G x = c*F x :=
    (div_eq_iff (h q).2).mp (k x q)
  refine ⟨c,?_,?_⟩
  · intro e
    have P := a z m
    rw [j z (mem_ball_self t),e,zero_mul,deficit,zero_sub,norm_neg,norm_zero] at P
    linarith only [P,norm_pos_iff.mpr l]
  exact fun x q ↦ g.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul f) b (s m) (eventually_of_mem (ball_mem_nhds _ t) j) q

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
