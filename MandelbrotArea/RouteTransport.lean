module

public import MandelbrotArea.RouteDisk
public import MandelbrotArea.MarkedSlope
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
# Control of a multiplier derivative at a contact reached from one step away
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
variable {v w : ℂ} {δ t : ℝ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages
namespace Route

public lemma norm_transfer (h : Marked.Based a R n g) (x : ℂ) :
    dist x a * ‖transport a R n g x‖ = R * phaseValue x n (g x) := by
  rw [dist_eq_norm,← norm_mul,h.at_other,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h.pos,mul_assoc]
  rfl

@[expose] public def limit (L B A : ℝ) :=
  Real.exp (2 * Real.log (factor L B * (16*A) + 1) * 2) * (16*A)

public lemma limit_pos (L B : ℝ) (u : 0 < A) : 0 < limit L B A := by
  unfold limit; positivity

public lemma local_bound (l : 0 ≤ L) (b : 1 ≤ B) (u : 0 < A)
    (h : AnalyticOnNhd ℂ f (ball x R)) (p : 0 < R)
    (w : ∀ z ∈ ball x R, 1 ≤ factor L B * ‖f z‖)
    (e : ‖f x‖ ≤ 16*A) (t : 3 * dist x y ≤ 2*R) : ‖f y‖ ≤ limit L B A := by
  have k := factor_pos l b
  have j : 1 < factor L B * (16*A)+1 := by linarith only [mul_pos k u]
  exact (harnack p k j h w (by linarith only [mul_le_mul_of_nonneg_left e k.le])
    (mem_ball.mpr (by rw [dist_comm]; linarith only [p,t]))
    (show dist x y ≤ 2*(R-dist x y) by linarith only [t])).trans
      (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)

namespace Site
variable (h : Site c x g n D L B) (l : 0 ≤ L)
include h l

public lemma disk_floor (m : a ∈ ball x (3*D)) (e : g a = a)
    (z) (u : z ∈ closedBall a (8*D)) :
    1 ≤ factor L B * ‖transport a (16*D) n g z‖ := by
  have k := h.anchor m e
  have p := h.pos
  have b : closedBall a (8*D) ⊆ ball a (16*D) := closedBall_subset_ball (by linarith)
  refine minimum (by positivity) (k.transport_ana.mono b)
    (fun _ y ↦ k.transport_nonzero (b y) (h.sole m e (b y))) ?_ u
  intro y v
  have d := norm_transfer k y
  rw [← phase_norm,mem_sphere.mp v] at d
  have a := h.edge l m e v
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left a p.le,congrArg (factor L B * ·) d,p]

public lemma price (u : 0 < A) (k : phaseValue x n (g x) ≤ A)
    (m : a ∈ ball x (3*D)) (e : g a = a) (d : D ≤ dist x a) :
    D * ‖centerDerivative a n‖ ≤ limit L B A := by
  have p := h.pos
  have q := h.anchor m e
  have s : ball x (5*D) ⊆ closedBall a (8*D) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      rw [dist_comm]; linarith only [mem_ball.mp m]))
  have w := norm_transfer q x
  have y : ‖transport a (16*D) n g x‖ ≤ 16*A :=
    le_of_mul_le_mul_left (by
      linarith only [mul_le_mul_of_nonneg_left k p.le,w,mul_le_mul_of_nonneg_right d
        (norm_nonneg (transport a (16*D) n g x))]) p
  have t := local_bound l h.one u (q.transport_ana.mono
    (s.trans (closedBall_subset_ball (by linarith : 8*D < 16*D)))) (by positivity)
    (fun _ b ↦ h.disk_floor l m e _ (s b)) y
    (y:=a) (by rw [dist_comm]; linarith only [p,mem_ball.mp m])
  rw [q.at_base,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.pos.le,
    Complex.norm_two] at t
  linarith only [t,limit_pos L B u]

end Site

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
