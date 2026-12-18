module

public import MandelbrotArea.PeerControl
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
Bound a displacement normalized by a moving marked point using a second moving point.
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


public structure Avoids (F : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop where
  ana : AnalyticOnNhd ℂ F (ball a R)
  zero : ∀ z ∈ ball a R, F z ≠ 0
  one : ∀ z ∈ ball a R, F z ≠ 1

public lemma avoids (u : AnalyticOnNhd ℂ f (ball a R))
    (s : AnalyticOnNhd ℂ Y (ball a R)) (v : AnalyticOnNhd ℂ Z (ball a R))
    (b : ∀ z ∈ ball a R, Z z ≠ Y z)
    (e : ∀ z ∈ ball a R, f z ≠ Y z) (w : ∀ z ∈ ball a R, f z ≠ Z z) :
    Avoids (Graphs.relative f Y Z) a R := by
  have d (z) (hz : z ∈ ball a R) := sub_ne_zero.mpr (b z hz)
  exact ⟨fun z hz ↦ ((u z hz).sub (s z hz)).div ((v z hz).sub (s z hz)) (d z hz),
    fun z hz ↦ div_ne_zero (sub_ne_zero.mpr (e z hz)) (d z hz),
    fun z hz k ↦ w z hz (sub_left_inj.mp ((div_eq_one_iff_eq (d z hz)).mp k))⟩

public lemma same_origin (l : 64 ≤ L) (p : 0 < R)
    (s : Avoids F a R) (t : Avoids h a R) (e : F a = h a)
    (j : |Real.log ‖F a‖| ≤ Real.log (1+65536*(Real.exp L)^2))
    (y : x ∈ ball a (safe R)) : ‖1-F x/h x‖ ≤ Real.exp L := by
  have b := small_change l s.ana p s.zero s.one j y
  have c := small_change l t.ana p t.zero t.one (by rwa [← e]) y
  rw [← e] at c
  have f := norm_pos_iff.mpr (s.zero x (safe_sub p y))
  have g := norm_pos_iff.mpr (t.zero x (safe_sub p y))
  have r : ‖F x/h x‖ ≤ Real.exp (L/2) := by
    rw [norm_div,← Real.log_le_iff_le_exp (div_pos f g),Real.log_div f.ne' g.ne']
    linarith only [(abs_le.mp b).2,(abs_le.mp c).1]
  have v : 2 ≤ Real.exp (L/2) := by linarith only [Real.add_one_le_exp (L/2),l]
  apply (norm_sub_le _ _).trans
  rw [norm_one,show Real.exp L = Real.exp (L/2)*Real.exp (L/2) by
    rw [← Real.exp_add,add_halves]]
  nlinarith only [v,r]

public lemma relative_bound (l : 64 ≤ L) (p : 0 < R)
    (k : AnalyticOnNhd ℂ g (ball a R)) (e : g a = a)
    (s : AnalyticOnNhd ℂ Y (ball a R)) (v : AnalyticOnNhd ℂ Z (ball a R))
    (b : ∀ z ∈ ball a R, Z z ≠ Y z)
    (m : ∀ z ∈ ball a R, z ≠ Y z) (w : ∀ z ∈ ball a R, z ≠ Z z)
    (f : ∀ z ∈ ball a R, g z ≠ Y z) (t : ∀ z ∈ ball a R, g z ≠ Z z)
    (j : |Real.log (dist a (Y a) / dist (Y a) (Z a))| ≤ Real.log (1+65536*(Real.exp L)^2))
    (y : x ∈ ball a (safe R)) : ‖Graphs.relative id g Y x‖ ≤ Real.exp L := by
  have r := same_origin l p (avoids (analyticOnNhd_id (𝕜:=ℂ)) s v b m w) (avoids k s v b f t)
    (by simp [Graphs.relative,e]) (by
      change |Real.log ‖Graphs.relative id Y Z a‖| ≤ _
      rw [Graphs.relative,norm_div,id_eq,← dist_eq_norm,← dist_eq_norm,dist_comm (Z a)]
      exact j) y
  have x₁ := sub_ne_zero.mpr (b x (safe_sub p y))
  have x₂ := sub_ne_zero.mpr (f x (safe_sub p y))
  refine le_trans (le_of_eq (congrArg norm ?_)) r
  simp only [Graphs.relative,id_eq]
  rw [div_div_div_cancel_right₀ x₁,← neg_sub (g x) (Y x),div_neg]
  field_simp
  ring

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
