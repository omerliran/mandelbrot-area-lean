module

public import MandelbrotArea.PreimageGap
public import MandelbrotArea.PhaseInjection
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A logarithmic spacing test from omitted dynamical values.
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
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

@[expose] public def Targets (a : ℂ) (n : ℕ) (L : ℝ) :=
  ∀ i, i+1 < n → ∃ y : ℂ, y ≠ 0 ∧ Earlier a (n-i) y ∧
    |Real.log (‖critical i a‖/‖y‖)| ≤ L

public lemma control (o : 0 < R) (l : 0 ≤ L) (s : Peers.Avoids F a R)
    (b : |Real.log ‖F a‖| ≤ L) (t : x ∈ ball a (safe R/(L+12))) :
    ‖F x‖ ≤ 3*‖F a‖ := by
  obtain ⟨h,p,_,w⟩ := s.ana.exists_log s.zero
  have q : x ∈ ball a (safe R) := ball_subset_ball (div_le_self (safe_pos o).le
    (by linarith : 1 ≤ L+12)) t
  have f := log_step p o (fun z hz ↦ by rw [← w z hz]; exact s.one z hz) q
  rw [w _ (mem_ball_self o),Complex.norm_exp,Real.log_exp] at b
  have k := (lt_div_iff₀ (by linarith : 0 < L+12)).mp (mem_ball.mp t)
  unfold safe at k
  have y := Complex.abs_re_le_norm (h x-h a)
  rw [Complex.sub_re] at y
  have v : (h x).re ≤ 1+(h a).re := by
    have r : ‖h x-h a‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ o
      linarith only [f,k,mul_le_mul_of_nonneg_left b (dist_nonneg (x:=x) (y:=a)),o]
    linarith only [y,r,le_abs_self ((h x).re-(h a).re)]
  rw [w _ (safe_sub o q),w _ (mem_ball_self o),Complex.norm_exp,Complex.norm_exp]
  exact (Real.exp_le_exp.mpr v).trans (by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le)

public lemma factor_linear (o : 0 < R) (s : Peers.Avoids (Graphs.relative f Y Z) a R)
    (b : ∀ z ∈ ball a R, Z z ≠ Y z)
    (p : 1 ≤ B) (k : dist (f a) (Y a) ≤ B * dist (Z a) (Y a))
    (t : x ∈ ball a (safe R/(B+12))) : dist (f x) (Y x) ≤ 3*B*dist (Z x) (Y x) := by
  have q (z) (m : z ∈ ball a R) := norm_pos_iff.mpr (sub_ne_zero.mpr (b _ m))
  have w := ball_subset_ball (div_le_self (safe_pos o).le (by linarith : 1 ≤ B+12)) t
  have e : ‖Graphs.relative f Y Z a‖ ≤ B := by
    rw [Graphs.relative,norm_div,div_le_iff₀ (q _ (mem_ball_self o)),← dist_eq_norm,← dist_eq_norm]
    exact k
  rw [← div_le_iff₀ (dist_pos.mpr (b _ (safe_sub o w))),dist_eq_norm,dist_eq_norm,← norm_div]
  change ‖Graphs.relative f Y Z x‖ ≤ _
  rcases le_total ‖Graphs.relative f Y Z a‖ 1 with h|h
  · exact (omitted_bound s.ana o s.zero s.one le_rfl h w).trans (by linarith only [p])
  refine (control o (by linarith : 0 ≤ B) s ?_ t).trans
    (mul_le_mul_of_nonneg_left e (by norm_num))
  rw [abs_of_nonneg (Real.log_nonneg h)]
  exact (Real.log_le_sub_one_of_pos (by linarith : 0 < ‖Graphs.relative f Y Z a‖)).trans
    (by linarith only [e])

namespace Nearest
variable (found : Nearest a n r)
include found

public lemma at_target (l : 0 ≤ L) (k : i+1 < n)
    (v : ∃ y : ℂ, y ≠ 0 ∧ Earlier a (n-i) y ∧ |Real.log (‖critical i a‖/‖y‖)| ≤ L)
    (t : x ∈ ball a (safe r/(L+12))) :
    ‖(quad a)^[i] x‖ ≤ 3 * ‖critical i a‖ := by
  obtain ⟨y,e,⟨j,u,b⟩,q⟩ := v
  let F := fun z ↦ (quad a)^[i] z / y
  have d : Peers.Avoids F a r := by
    refine ⟨fun z _ ↦ (iterate_entire _ _ z (mem_univ _)).div_const,?_,?_⟩
    · intro z h
      exact div_ne_zero (fun w ↦ (mem_ball.mp h).not_ge
        (found.minimum z ⟨i,by omega,w⟩)) e
    intro z h p
    have g := (div_eq_one_iff_eq e).mp p
    apply (mem_ball.mp h).not_ge
    exact found.minimum z ⟨j+i,by omega,by rw [iterate_add_apply,g]; exact b⟩
  have p := control found.positive l d (by
    unfold F; rw [norm_div,← critical_eq]; exact q) t
  unfold F at p
  rwa [norm_div,norm_div,← critical_eq,← mul_div_assoc,div_le_div_iff_of_pos_right
    (norm_pos_iff.mpr e)] at p

public lemma target_bound (l : 0 ≤ L) (v : Targets a n L) (k : i+1 < n)
    (t : x ∈ ball a (safe r/(L+12))) :
    ‖(quad a)^[i] x‖ ≤ 3 * ‖critical i a‖ :=
  found.at_target l k (v i k) t

end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
