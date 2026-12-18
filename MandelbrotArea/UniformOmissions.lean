module

public import MandelbrotArea.MotionTravel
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
# Uniform two value estimates on compact subdisks

The radius need not be centered at the initial marked parameter.
The estimate only uses the ratio between the travel distance and
the available margin to the boundary.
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

variable {U : Set ℂ}

public def count (m : ℕ) (L : ℝ) := (span_covers m L).choose
public lemma count_spec (m : ℕ) (L : ℝ) : L ≤ span m (count m L) := (span_covers m L).choose_spec

@[expose] public def inflate (B : ℝ) : ℕ → ℝ
  | 0 => B
  | m+1 => 3 * (inflate B m)^2

public lemma inflate_one (p : 1 ≤ B) (m : ℕ) : 1 ≤ inflate B m := by
  induction m with
  | zero => exact p
  | succ m ih => rw [inflate]; nlinarith only [ih]

@[expose] public def cost (L B : ℝ) := inflate B (count 0 L)

public lemma cost_one (p : 1 ≤ B) (L : ℝ) : 1 ≤ cost L B := inflate_one p _

public lemma Omits.sub (h : Omits f b R) (s : ball a D ⊆ ball b R) :
    Omits f a D :=
  ⟨h.ana.mono s,fun _ k ↦ h.nz _ (s k),fun _ k ↦ h.ne _ (s k)⟩

public lemma Omits.inv (h : Omits f b R) : Omits (fun z ↦ (f z)⁻¹) b R :=
  ⟨fun t v ↦ (h.ana t v).inv (h.nz _ v),fun _ v ↦ inv_ne_zero (h.nz _ v),
    fun _ v e ↦ h.ne _ v (inv_eq_one.mp e)⟩

public theorem Omits.across (h : Omits f b R) (k : Convex ℝ U)
    (p : a ∈ U) (v : x ∈ U) (u : 0 < D) (d : ∀ z ∈ U, ball z D ⊆ ball b R)
    (l : dist a x ≤ D*L) (j : 1 ≤ B) (y : ‖f a‖ ≤ B) :
    ‖f x‖ ≤ cost L B := by
  apply travel (P:=fun n x ↦ ‖f x‖ ≤ inflate B n) k p u (show ‖f a‖ ≤ inflate B 0 from y)
    _ v (l.trans (mul_le_mul_of_nonneg_left (count_spec 0 L) u.le))
  intro i z s t _ e m
  have o := h.sub (d z s)
  rw [inflate]
  exact omitted_bound o.ana u o.nz o.ne (inflate_one j i) m (mem_ball.mpr (by
    rw [safe,div_eq_mul_one_div]
    exact e.trans_lt (mul_lt_mul_of_pos_left (step_small _) u)))

public structure Core (b : ℂ) (R r D L : ℝ) : Prop where
  pos : 0 < D
  room : D+r ≤ R
  scale : 2*r ≤ D*L

namespace Core
variable (h : Core b R r D L)
include h

public lemma sub (p : a ∈ closedBall b r) : ball a D ⊆ ball b R :=
  ball_subset_ball' (by linarith only [h.room,mem_closedBall.mp p])

public lemma inside (p : a ∈ closedBall b r) : a ∈ ball b R := h.sub p (mem_ball_self h.pos)

public lemma dist_le (p : a ∈ closedBall b r) (v : x ∈ closedBall b r) :
    dist a x ≤ D*L := by
  linarith only [h.scale,dist_triangle_right a x b,mem_closedBall.mp p,mem_closedBall.mp v]

public lemma apply (p : a ∈ closedBall b r) (v : x ∈ closedBall b r)
    (y : Omits f b R) (j : 1 ≤ B) (w : ‖f a‖ ≤ B) :
    ‖f x‖ ≤ cost L B :=
  y.across (convex_closedBall b r) p v h.pos (fun _ ℓ ↦ h.sub ℓ) (h.dist_le p v) j w

end Core

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
