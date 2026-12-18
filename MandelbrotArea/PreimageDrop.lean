module

public import MandelbrotArea.PreimageSeparation
public import MandelbrotArea.ContactCoverageTest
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
# An empty parameter disk forces a decrease in the distance to the preimages of zero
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

open Cluster

/-- The first preimage at the final depth beats every shorter preimage
by the prescribed factor. -/
@[expose] public def Drop (c : ℂ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ x, (quad c)^[n] x = 0 ∧ ∀ y, Earlier c n y → B * dist x c ≤ dist y c

public lemma Nearest.point_drop (found : Nearest a n r) (s : Anchor a R n g)
    (high : gapCost 4096 < R*‖centerDerivative a n‖)
    (l : 1 ≤ B) (b : 10^98*B*dist c a < R) : ∀ y, Earlier c n y → B * dist (g c) c ≤ dist y c := by
  have m : 10^98 * dist c a < R := by
    linarith only [b,mul_le_mul_of_nonneg_right l (dist_nonneg (x:=c) (y:=a))]
  have v : c ∈ ball a (band R) :=
    mem_ball.mpr (by unfold band safe; linarith only [s.pos,m])
  have h : c ∈ ball a R := safe_sub s.pos (ball_subset_ball (band_le s.pos) v)
  rintro y ⟨i,u,e⟩
  obtain ⟨Y,w,t⟩ := Punctures.extend s.free h u.le e
  have d := found.movement s high u w v
  rw [t,dist_comm c] at d
  by_cases e₀ : c = a
  · subst c
    rw [s.base,dist_self,mul_zero]
    exact dist_nonneg
  have p := dist_pos.mpr e₀
  apply le_of_mul_le_mul_left _ p
  linarith only [d,mul_le_mul_of_nonneg_right b.le (dist_nonneg (x:=g c) (y:=c)),
    mul_le_mul_of_nonneg_right m.le (dist_nonneg (x:=g c) (y:=c)),
    mul_le_mul_of_nonneg_left (dist_triangle_right y (g c) c) p.le,
    mul_nonneg p.le (dist_nonneg (x:=y) (y:=c))]

public lemma Nearest.drop (found : Nearest a n r) (s : Anchor a R n g)
    (high : gapCost 4096 < R*‖centerDerivative a n‖)
    (l : 1 ≤ B) (b : 10^98*B*dist c a < R) : Drop c n B := by
  have t : c ∈ ball a R := mem_ball.mpr (by
    linarith only [b,mul_le_mul_of_nonneg_right l (dist_nonneg (x:=c) (y:=a)),
      dist_nonneg (x:=c) (y:=a)])
  exact ⟨g c,s.pull.ends c t,found.point_drop s high l b⟩

public theorem drop_of_gap (u : c ∉ attracting) (p : 0 < period H-1)
    (l : 1 ≤ B) (v : cost B ≤ δ) (w : Contacts.Gap c H δ) : Drop c (period H-1) B := by
  let a := (central H).val
  have h : 0 < dist c a := center_dist_pos u H
  have y : 1 ≤ dist c a * (4*jac H) := by
    by_contra! k
    have := jac_pos H
    exact outside_component u H ((center_estimate H).1 (mem_ball.mpr
      ((lt_div_iff₀ (by positivity)).mpr k)))
  have e : 0 < δ * dist c a := mul_pos (one_pos.trans_le ((cost_large l).trans v)) h
  have m : clear a (δ * dist c a) (period H-1) := by
    intro x b
    apply w.2
    apply mem_ball.mpr
    rw [dist_comm]
    change dist c x < (1+δ)*dist c a
    linarith only [mem_ball.mp b,dist_triangle_right c x a]
  obtain ⟨r,t⟩ := nearest_exists (central_hit H) p (before H (Dirichlet.center_in H))
  obtain ⟨g,k⟩ := t.anchor e m
  unfold cost at v
  have j : 0 < B := one_pos.trans_le l
  have z := gapCost_pos 4096
  have i : 8*gapCost 4096 * dist c a < δ * dist c a := by
    linarith only [mul_le_mul_of_nonneg_right v h.le,mul_pos j h]
  apply t.drop k _ l
  · linarith only [mul_le_mul_of_nonneg_right v h.le,mul_pos z h,mul_pos j h]
  change gapCost 4096 < δ * dist c a / 2 * jac H
  linarith only [mul_lt_mul_of_pos_right i (jac_pos H),mul_le_mul_of_nonneg_left y z.le]

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
