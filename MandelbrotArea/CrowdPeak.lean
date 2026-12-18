module

public import MandelbrotArea.CrowdGap
public import MandelbrotArea.ShapeArea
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
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Choosing an isolated center in a disk with no earlier roots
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
open Complex (exp)
namespace Crowd
open Double
variable {h F : ℂ → ℂ} {d M : ℝ}

open Polynomial Shape

@[expose] public def score (a : ℂ) (R : ℝ) (n : ℕ) (x : ℂ) :=
  (R-dist x a)*‖centerDerivative x n‖

public lemma peak (hit : critical n b = 0) (p : 0 < score a R n b) :
    ∃ x ∈ ball a R, critical n x = 0 ∧
      ∀ z, critical n z = 0 → score a R n z ≤ score a R n x := by
  let Z := ((gleason n).aroots ℂ).toFinset
  have e (x : ℂ) : x ∈ Z ↔ critical n x = 0 := by
    rw [Multiset.mem_toFinset,mem_aroots,gleason_eval]
    exact and_iff_right (gleason_monic _).1.ne_zero
  obtain ⟨x,hx,m⟩ := Z.exists_max_image (score a R n) ⟨b,(e _).mpr hit⟩
  have v := p.trans_le (m _ ((e _).mpr hit))
  refine ⟨x,mem_ball.mpr ?_,(e _).mp hx,fun z u ↦ m z ((e z).mpr u)⟩
  by_contra! q
  exact v.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) (norm_nonneg _))

public theorem select (w : clear a R n) (u : 0 < A) (e : critical n b = 0)
    (l : A * rate A ≤ score a R n b) :
    ∃ x ∈ ball a R, ∃ r : ℝ, Region x r n A ∧ critical n x = 0 ∧
      2*r ≤ R-dist x a ∧ 2*r*‖centerDerivative x n‖ = A * rate A := by
  have h := rate_pos u.le
  have m := mul_pos u h
  obtain ⟨x,t,f,y⟩ := peak e (m.trans_le l)
  have j := l.trans (y _ e)
  have z : 0 < ‖centerDerivative x n‖ := norm_pos_iff.mpr
    (centerDerivative_ne f (w _ t))
  let r := A * rate A / (2 * ‖centerDerivative x n‖)
  have p : 0 < r := by unfold r; positivity
  have d : 2*r*‖centerDerivative x n‖ = A * rate A := by
    unfold r
    field_simp
  have k : 2*r ≤ R-dist x a := le_of_mul_le_mul_right (d.trans_le j) z
  have s : ball x (2*r) ⊆ ball a R := ball_subset_ball' (by linarith)
  refine ⟨x,t,r,⟨p,u.le,fun _ q ↦ w _ (s q),?_⟩,f,k,d⟩
  intro c q i
  have b : (R-dist x a)/2 ≤ R-dist c a := by
    linarith only [dist_triangle c x a,mem_closedBall.mp q,k]
  have g := (mul_le_mul_of_nonneg_right b (norm_nonneg (centerDerivative c n))).trans (y _ i)
  have a₁ : ‖centerDerivative c n‖ ≤ 2*‖centerDerivative x n‖ := by
    apply le_of_mul_le_mul_left _ (show 0 < R-dist x a by linarith only [k,p])
    unfold score at g
    linarith only [g]
  rw [← d]
  linarith only [mul_le_mul_of_nonneg_left a₁ p.le]

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
