module

public import MandelbrotArea.PhaseReciprocal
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
# Solving the minimum problem inside the small multiplier disks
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
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Carve.Clearance

@[expose] public def low (L : ℝ) := 1/(256*(L+1))

public lemma low_limits (l : 0 ≤ L) : 0 < low L ∧ 2 * low L ≤ 1/2 := by
  unfold low
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

public lemma fits_component (s : c ∉ H.val) (l : 0 ≤ L) (p : 0 < D)
    (t : dist c x ≤ L * D) (k : ‖w‖ ≤ low L) (e : Dirichlet.g H w = x) :
    MapsTo (Dirichlet.g H) (closedBall 0 (2*low L)) (ball x D) := by
  obtain ⟨o,u⟩ := low_limits l
  have m := component_increment H s (k.trans (by linarith))
  rw [e] at m
  have d := mul_le_mul_of_nonneg_left k (show 0 ≤ 16*dist c (central H).val by positivity)
  have b : 256*(L+1)*low L = 1 := mul_div_cancel₀ _ (by positivity)
  have y : dist c (central H).val * low L < D/128 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 256*(L+1) by positivity)
    have q := congrArg (dist c (central H).val * ·) b
    linarith only [dist_triangle c x (central H).val,t,m,d,p,q,
      mul_nonneg (mul_nonneg l (dist_nonneg (x:=c) (y:=(central H).val))) o.le,
      mul_pos o (dist_pos.mpr (show c ≠ (central H).val from fun e ↦ s (e.symm ▸ Dirichlet.center_in H)))]
  intro z v
  have h := mem_closedBall_zero_iff.mp v
  have a := component_increment H s (h.trans u)
  apply mem_ball.mpr
  linarith only [dist_triangle_right (Dirichlet.g H z) x (central H).val,y,a,m,d,p,
    mul_le_mul_of_nonneg_left h (dist_nonneg (x:=c) (y:=(central H).val))]

public lemma fits (s : c ∉ attracting) (l : 0 ≤ L) (p : 0 < D)
    (t : dist c x ≤ L * D) (k : ‖w‖ ≤ low L) (e : Dirichlet.g H w = x) :
    MapsTo (Dirichlet.g H) (closedBall 0 (2*low L)) (ball x D) :=
  fits_component (outside_component s H) l p t k e

public theorem phase_floor_ball (s : c ∉ attracting) (l : 0 ≤ L) (p : 0 < D)
    (t : dist c x ≤ L*D) (h : Pull x D n g) (d : clear x D n)
    (k : 1 ≤ B) (b : ∀ y ∈ ball x D, Near y (g y) n B)
    (e : ∀ y ∈ ball x D, g y ≠ y) :
    1 ≤ 10^121 * B / low L * ‖phaseMap g n x‖ := by
  obtain ⟨o,u⟩ := low_limits l
  have a (z) (m : z ∈ ball x D) (v : Outside z (n+1) (low L)) :
      1 ≤ 10^121 * B / low L * ‖phaseMap g n z‖ := by
    rw [phase_norm,div_mul_eq_mul_div,le_div_iff₀ o,one_mul]
    exact (b z m).phase_floor k o (by linarith) v (h.ends _ m)
  by_cases v : Outside x (n+1) (low L)
  · exact a _ (mem_ball_self p) v
  unfold Outside at v
  push Not at v
  obtain ⟨H,_,w,i,j⟩ := v
  have m := fits s l p t i j
  have y : closedBall (0:ℂ) (2*low L) ⊆ disk := closedBall_subset_ball (by linarith)
  have r : AnalyticOnNhd ℂ (phaseMap g n ∘ Dirichlet.g H) (closedBall 0 (2*low L)) :=
    fun z v ↦ (phase_ana h _ (m v)).comp
      ((show AnalyticOnNhd ℂ (Dirichlet.g H) disk from (inverseBranch (central H)).analytic) z (y v))
  rw [← j]
  refine minimum (x:=w) (f:=phaseMap g n ∘ Dirichlet.g H) (by positivity) r (fun z v ↦ phase_ne h d (m v) (e _ (m v))) ?_
    (mem_closedBall_zero_iff.mpr (show ‖w‖ ≤ 2*low L by linarith))
  intro z v
  have z' := sphere_subset_closedBall v
  exact a (Dirichlet.g H z) (m z') (outside_boundary (ε:=low L) H (y z') (by
    rw [mem_sphere,dist_zero_right] at v
    linarith only [v,o]) _)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
