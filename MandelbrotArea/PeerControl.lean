module

public import MandelbrotArea.PeerInner
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Control from omitted values, and propagation beyond the zero-free radius.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

public lemma slow_real (s : AnalyticOnNhd ℂ F (ball a R)) (o : 0 < R)
    (v : ∀ z ∈ ball a R, F z ≠ 0) (u : ∀ z ∈ ball a R, F z ≠ 1)
    (w : x ∈ ball a (safe R)) :
    10000 * |Real.log ‖F x‖ - Real.log ‖F a‖| ≤ |Real.log ‖F a‖| + 12 := by
  obtain ⟨g,k,_,b⟩ := s.exists_log v
  have t := slow k o (fun z hz ↦ by rw [← b z hz]; exact u z hz) w
  have j := Complex.abs_re_le_norm (g x-g a)
  rw [Complex.sub_re] at j
  rw [b x (safe_sub o w),b a (mem_ball_self o),Complex.norm_exp,Complex.norm_exp,
    Real.log_exp,Real.log_exp]
  linarith only [j,t]

public lemma small_ratio (l : 64 ≤ L) (s : AnalyticOnNhd ℂ F (ball a R)) (o : 0 < R)
    (v : ∀ z ∈ ball a R, F z ≠ 0) (u : ∀ z ∈ ball a R, F z ≠ 1)
    (b : ‖F a‖ ≤ 4*Real.exp L) (w : x ∈ ball a (safe R)) :
    ‖F x‖ ≤ Real.exp (5/4*L) := by
  have q := Real.log_le_log (norm_pos_iff.mpr (v a (mem_ball_self o))) b
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at q
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr (v x (safe_sub o w)))).mp
  have j := slow_real s o v u w
  have d := le_abs_self (Real.log ‖F x‖-Real.log ‖F a‖)
  rcases le_total 0 (Real.log ‖F a‖) with m|m
  · rw [abs_of_nonneg m] at j
    linarith only [q,j,l,d,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [abs_of_nonpos m] at j
  linarith only [j,l,m,d]

public lemma small_change (l : 64 ≤ L) (s : AnalyticOnNhd ℂ F (ball a R)) (o : 0 < R)
    (v : ∀ z ∈ ball a R, F z ≠ 0) (u : ∀ z ∈ ball a R, F z ≠ 1)
    (b : |Real.log ‖F a‖| ≤ Real.log (1+65536*(Real.exp L)^2))
    (w : x ∈ ball a (safe R)) :
    |Real.log ‖F x‖-Real.log ‖F a‖| ≤ L/4 := by
  have j := slow_real s o v u w
  have t : 1 ≤ (Real.exp L)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith))
  have i := Real.log_le_log (by positivity) (show 1+65536*(Real.exp L)^2 ≤
    65537*(Real.exp L)^2 by linarith only [t])
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Real.log_exp] at i
  norm_num at i
  linarith only [j,l,b,i,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<65537)]

@[expose] public def outer (d : ℝ) := 2*d*Real.exp 120

public lemma outer_le (p : 0 < d) : 2*d ≤ outer d :=
  le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))

public theorem propagate (p : 0 < d) (l : 0 < L) (s : AnalyticOnNhd ℂ F (ball a (outer d)))
    (e : F a = 0) (h : ∀ y ∈ ball a d, F y = 0 → y = a)
    (u : ∀ y ∈ ball a (outer d), ‖F y‖ ≤ Real.exp L)
    (v : deriv F a ≠ 0) (w : d * ‖deriv F a‖ ≤ Real.exp (-15/8*L))
    (t : x ∈ ball a (2*d)) : ‖F x‖ ≤ Real.exp (-3/2*L) := by
  have q : ball a d ⊆ ball a (outer d) := ball_subset_ball (by linarith only [outer_le p,p])
  exact annulus p l.le s u (fun _ ↦ inner p l (s.mono q) e h (fun _ z ↦ u _ (q z)) v w) t

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
