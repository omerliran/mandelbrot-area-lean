module

public import MandelbrotArea.PreimageDiagonal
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
Comparison of the separation of equal-period centers to the separation of preimages in the dynamical plane.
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

@[expose] public def cost (B : ℝ) := 10^100*B + 8*gapCost 4096

public lemma cost_large (u : 1 ≤ B) : 1 ≤ cost B := by
  unfold cost
  linarith only [gapCost_pos 4096,u]

public theorem convert (o : 0 < R) (w : clear (central H).val R (period H-1))
    (z : critical (period H-1) b = 0) (e : b ≠ (central H).val)
    (u : 1 ≤ B) (d : cost B*dist b (central H).val < R) :
    ∃ x, (quad (central H))^[period H-1] x = 0 ∧ x ≠ (central H).val ∧
      ∀ y, Earlier (central H) (period H-1) y →
        B*dist x (central H).val < dist y (central H).val := by
  have p : 0 < period H-1 := by
    by_contra! l
    have v := (central_hit H).hit
    rw [Nat.eq_zero_of_le_zero l] at v z
    exact e (z.trans v.symm)
  obtain ⟨r,k⟩ := nearest_exists (central_hit H) p (before H (Dirichlet.center_in H))
  obtain ⟨g,s⟩ := k.anchor o w
  have m := jac_pos H
  have j := dist_pos.mpr e
  have q : 1 ≤ dist b (central H).val * (4*jac H) := by
    by_contra! l
    have a := (center_estimate H).1 (mem_ball.mpr
      ((lt_div_iff₀ (by positivity)).mpr l))
    exact e (center_unique a (Dirichlet.center_in H) z (central_hit H).hit)
  have t := gapCost_pos 4096
  unfold cost at d
  have high : gapCost 4096 < R/2*jac H := by
    have b : 8*gapCost 4096*dist b (central H).val < R := by
      linarith only [d,mul_nonneg (zero_le_one.trans u) j.le]
    linarith only [mul_lt_mul_of_pos_right b m,mul_le_mul_of_nonneg_left q t.le]
  have v : 10^99*B*dist b (central H).val < R/2 := by
    linarith only [d,mul_pos j t,o]
  obtain ⟨x,h,l,y⟩ := k.near_preimage s high z e u v
  exact ⟨x,h,l,fun _ a ↦ y.trans_le (k.minimum _ a)⟩

@[expose] public def Spaced (a : ℂ) (n : ℕ) (B : ℝ) :=
  ∀ x, (quad a)^[n] x = 0 → x ≠ a → ∃ y, Earlier a n y ∧ dist y a ≤ B*dist x a

public theorem compare (o : 0 < R) (w : clear (central H).val R (period H-1))
    (z : critical (period H-1) b = 0) (e : b ≠ (central H).val)
    (u : 1 ≤ B) (q : Spaced (central H) (period H-1) B) :
    R ≤ cost B*dist b (central H).val := by
  by_contra! d
  obtain ⟨x,h,l,v⟩ := convert o w z e u d
  obtain ⟨y,m,t⟩ := q _ h l
  exact (v _ m).not_ge t

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
