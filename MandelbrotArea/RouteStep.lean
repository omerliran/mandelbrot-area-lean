module

public import MandelbrotArea.RouteTransport
public import MandelbrotArea.RouteContinuous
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
# Advancing the phase estimate until a contact occurs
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

open Preimages
namespace Route

@[expose] public def Untouched (x z : ℂ) (D : ℝ) (n : ℕ) :=
  ∀ g, Pull x (reach*D) n g → g x = z → ∀ a ∈ ball x D, g a ≠ a

public lemma Walk.off (w : Walk n D m x z) (p : 0 < D) (e : Untouched x z D n) :
    z ≠ x := by
  obtain ⟨g,j,t⟩ := w.branch
  exact fun v ↦ e _ j t _ (mem_ball_self p) (t.trans v)

namespace Site

variable (h : Site c x g n D L B)
include h

public lemma next_off (t : ∀ z ∈ ball x (3*D), g z ≠ z) (d : dist y x ≤ D) :
    Untouched y (g y) D n := by
  have p := h.pos
  have b : ball y D ⊆ ball x (3*D) := ball_subset_ball' (by linarith)
  have a : ball y D ⊆ ball x (reach*D) :=
    b.trans (ball_subset_ball (by linarith only [p,width p]))
  have k := restrict h.pull a
  intro f j e z m v
  have l := restrict j (ball_subset_ball (x:=y) (by linarith only [p,width p] : D ≤ reach*D))
  have u := identify (β:=id) (convex_ball y D).isPreconnected continuousOn_id
    k.ana.continuousOn (mapsTo_id _) l k.ends (mem_ball_self p) e z m
  exact t _ (b m) (u.symm.trans v)

public lemma advance (l : 0 ≤ L) (u : 0 < A) (k : phaseValue x n (g x) ≤ A)
    (t : ∀ z ∈ ball x (3*D), g z ≠ z) (d : dist y x ≤ D) :
    phaseValue y n (g y) ≤ limit L B A := by
  have p := h.pos
  have a : ball x (2*D) ⊆ ball x (reach*D) := ball_subset_ball (by linarith only [p,width p])
  rw [← phase_norm]
  apply local_bound l h.one u ((phase_ana h.pull).mono a) (by positivity)
    _ (by rw [phase_norm]; linarith) (by rw [dist_comm]; linarith)
  intro z m
  apply h.floor l (mem_closedBall.mpr (by linarith only [mem_ball.mp m,p]))
  exact fun _ b ↦ t _ (ball_subset_ball' (by linarith only [mem_ball.mp m]) b)

public theorem step (l : 0 ≤ L) (u : 0 < A) (k : phaseValue x n (g x) ≤ A)
    (e : Untouched x (g x) D n) (d : dist y x ≤ D) :
    (∃ H : ↑components, period H = n+1 ∧ score c H ≤ ((L+3)*limit L B A)^2) ∨
    (Untouched y (g y) D n ∧ phaseValue y n (g y) ≤ limit L B A) := by
  by_cases t : ∀ z ∈ ball x (3*D), g z ≠ z
  · exact .inr ⟨h.next_off t d,h.advance l u k t d⟩
  push Not at t
  obtain ⟨a,m,b⟩ := t
  have o := h.anchor m b
  have v := h.price l u k m b (le_of_not_gt (fun j ↦
    e g h.pull rfl _ (mem_ball.mpr ((dist_comm _ _).trans_lt j)) b))
  obtain ⟨H,rfl,j⟩ := Sublevel.exact_center o.first
  left
  refine ⟨H,j,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) ?_ 2⟩
  rw [jac,j,Nat.add_sub_cancel]
  have t : dist c (central H).val ≤ (L+3)*D := by
    linarith only [dist_triangle_right c (central H).val x,h.distance,mem_ball.mp m]
  exact (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left v (by linarith))

end Site

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
