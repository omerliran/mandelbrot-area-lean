module

public import MandelbrotArea.CubicGuardEnergy
public import MandelbrotArea.RimReturnPlaneTaylorCoverage
public import MandelbrotArea.RimReturnPlaneSeparatorModulus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# An extra visit in each annulus at a moving terminal return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Surgery.FlightPressure.Chart.Plane.Punctured.Moment
open Punctures.Contacts
variable {T θ ω : ℝ}

public theorem squeeze (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k j l n : ℕ} {x : ℂ}, Gap.Shielded c k B →
      j ≤ k → ‖x‖ ≤ T → l ∈ visits c k j x r → n ∈ visits c k j x r →
      l < n → proximity c k * ‖velocity c l - velocity c n‖ < ε := by
  obtain ⟨d,y,F⟩ := Exchange.Duration.Duo.Revisit.Separator.WeakReturn.uniform_flat s f
    b (show 1 ≤ T+1 by linarith) zero_lt_one e
  let r := min 1 (d/2)
  have u : r ≤ 1 := min_le_left ..
  refine ⟨r,lt_min one_pos (half_pos y),?_⟩
  intro k j l n x h m z p q w
  have J := post_size p z u
  have Y := norm_pos_iff.mpr (s.no_center k)
  rw [Punctured.Moment.point,norm_div,div_le_iff₀ Y] at J
  have Z := (mem_visits.mp q).1.trans m
  have P : dist (Punctured.Moment.point c k n) (Punctured.Moment.point c k l) ≤ d := by
    linarith only [(mem_visits.mp p).2,(mem_visits.mp q).2,
      show r ≤ d/2 from min_le_right ..,
      dist_triangle_right (Punctured.Moment.point c k n) (Punctured.Moment.point c k l) x]
  rw [Punctured.Moment.point,Punctured.Moment.point,scale_dist,div_le_iff₀ Y] at P
  rw [norm_sub_rev]
  exact (F h w Z J P).1

public lemma annulus (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K)
    (a₀ : 0 < η) (p : 0 < R) :
    ∃ r ε d : ℝ, 0 < r ∧ 0 < ε ∧ 0 < d ∧ d ≤ R ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Gap.Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      η ≤ proximity c k * ‖rate c k‖ → i < j → j ≤ k → ‖x‖ ≤ T →
      dist (Punctured.Moment.point c k i) x ≤ ε → dist (Punctured.Moment.point c k j) x ≤ ε →
      (visits c k j x d).card < (visits c k j x R).card := by
  obtain ⟨r,ε,θ,y,e,z,W⟩ := Punctured.Moment.cluster s f b t u N k₀ p
  obtain ⟨d,h,F⟩ := squeeze s f b t (mul_pos z a₀)
  let D := min d R
  have a : D ≤ R := min_le_right ..
  refine ⟨r,ε,D,y,e,lt_min h p,a,?_⟩
  intro k i j x H S g E V o m X Y Z
  by_contra! w
  have sub (l : ℕ) (l₀ : l ∈ visits c k j x R) : l ∈ visits c k j x d := by
    have U : visits c k j x D = visits c k j x R := by
      apply Finset.eq_of_subset_of_card_le _ w
      intro n v
      exact mem_visits.mpr ⟨(mem_visits.mp v).1,(mem_visits.mp v).2.trans a⟩
    rw [← U] at l₀
    exact mem_visits.mpr ⟨(mem_visits.mp l₀).1,(mem_visits.mp l₀).2.trans (min_le_left ..)⟩
  obtain ⟨l,L,n,Q,v,A,_⟩ := W H S g E o m X Y Z
  have M := F S m X (sub _ L) (sub _ Q) v
  have T₀ := mul_le_mul_of_nonneg_left A (proximity_pos s.exceptional_mem.2 k).le
  linarith only [M,T₀,mul_le_mul_of_nonneg_left V z.le]
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
