module

public import MandelbrotArea.ShapeAvoid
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
Uniform approximation of finitely many iterates, including all intermediate returns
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def radius (L : ℝ) : ℕ → ℝ
  | 0 => L
  | k+1 => radius L k ^ 2 + L

public lemma radius_bound (x : ‖a‖ ≤ L) (b : ‖z‖ ≤ L) (k : ℕ) :
    ‖(quad a)^[k] z‖ ≤ radius L k := by
  induction k with
  | zero => exact b
  | succ k ih =>
    rw [iterate_succ_apply',quad,radius]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih 2) x

public lemma radius_pos (l : 0 < L) (k : ℕ) : 0 < radius L k := by
  cases k <;> rw [radius] <;> positivity

public structure Blocks (H : ↑components) (k : ℕ) (L ε : ℝ) : Prop where
  regular : ∀ x, ‖project H x‖ ≤ L → dyn x (period H-1) ≠ 0
  approx : ∀ x, ‖project H x‖ ≤ L → ∀ y, ‖phase H x y‖ ≤ L → ∀ j ≤ k,
    ‖phase H x ((quad x)^[period H*j] y) -
      (quad (project H x))^[j] (phase H x y)‖ ≤ ε
  avoid : ∀ x, ‖project H x‖ ≤ L → ∀ y, ‖phase H x y‖ ≤ L → ∀ j < k,
    ∀ i, 0 < i → i < period H → L < ‖phase H x ((quad x)^[i+period H*j] y)‖

public theorem advance (m : Blocks H k L δ) (e : δ ≤ 1) (p : δ ≤ ε)
    (b : δ * (2*radius L k+1) ≤ ε/2)
    (s : Step H (L+radius L k+1) (ε/2)) (l : 0 < L) :
    Blocks H (k+1) L ε := by
  have h := radius_pos l k
  have f (x) (u : ‖project H x‖ ≤ L) (y) (v : ‖phase H x y‖ ≤ L) :
      ‖phase H x ((quad x)^[period H*k] y)‖ ≤ radius L k+1 :=
    (norm_le_norm_sub_add _ ((quad (project H x))^[k] (phase H x y))).trans
      (by linarith only [m.approx x u y v k le_rfl,radius_bound u v k,e])
  refine ⟨m.regular,?_,?_⟩
  · intro x u y v j t
    rcases (Nat.le_succ_iff.mp t) with a|rfl
    · exact (m.approx x u y v j a).trans p
    let z := (quad x)^[period H*k] y
    let U := phase H x z
    let V := (quad (project H x))^[k] (phase H x y)
    have g := s.approx x (by linarith only [u,h]) z
      (by unfold z; linarith only [f x u y v,l])
    have d : ‖U+V‖ ≤ 2*radius L k+1 := (norm_add_le _ _).trans
      (by unfold U V z; linarith only [f x u y v,radius_bound u v k])
    have a : ‖quad (project H x) U - quad (project H x) V‖ ≤ ε/2 := by
      rw [quad,quad,add_sub_add_right_eq_sub,show U^2-V^2 = (U-V)*(U+V) by ring,
        norm_mul]
      exact (mul_le_mul (m.approx x u y v k le_rfl) d (norm_nonneg _)
        ((norm_nonneg _).trans (m.approx x u y v k le_rfl))).trans b
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,iterate_succ_apply']
    exact (norm_sub_le_norm_sub_add_norm_sub _ (quad (project H x) U) _).trans
      ((add_le_add g a).trans (by linarith))
  intro x u y v j t i a w
  rcases (Nat.lt_succ_iff.mp t).eq_or_lt with rfl|d
  · rw [iterate_add_apply]
    exact lt_trans (by linarith only [h] : L < L+radius L j+1)
      (s.avoid x (by linarith only [h,u]) _ (by linarith only [f x u y v,l]) i a w)
  exact m.avoid x u y v j d i a w

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
