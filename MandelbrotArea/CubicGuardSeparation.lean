module

public import MandelbrotArea.CubicGuardClose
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
# Spatial isolation without an absolute velocity sum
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

public lemma crowd (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K)
    (a₀ : 0 < η) (p : 0 < R) (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < ε → Gap.Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      η ≤ proximity c k * ‖rate c k‖ → i < j → j ≤ k → ‖x‖ ≤ T →
      dist (Punctured.Moment.point c k i) x ≤ ε →
      dist (Punctured.Moment.point c k j) x ≤ ε →
      J ≤ (visits c k j x R).card := by
  induction J generalizing R with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _⟩
  | succ J ih =>
    obtain ⟨r,ε,d,y,e,o,_,W⟩ := annulus s f b t u N k₀ a₀ p
    obtain ⟨z,q,G⟩ := ih o
    refine ⟨min r (min ε z),lt_min y (lt_min e q),?_⟩
    intro k i j x H S g E V l m X Y Z
    have P := (min_le_right r (min ε z)).trans (min_le_left ..)
    have Q := (min_le_right r (min ε z)).trans (min_le_right ..)
    exact Nat.succ_le_of_lt ((G (H.trans_le Q) S g E V l m X (Y.trans Q) (Z.trans Q)).trans_lt
      (W (H.trans_le (min_le_left ..)) S g E V l m X (Y.trans P) (Z.trans P)))

/-- With a single bounded moment and a positive terminal derivative floor,
any close pair forces a small terminal logarithmic derivative in parameter
disk units. No bound on total parameter speed is needed. -/
public theorem separation (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K)
    (a₀ : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k i j : ℕ}, ‖critical k c‖ < ε → Gap.Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      i < j → j ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ ε*‖critical k c‖ →
      proximity c k * ‖rate c k‖ < η := by
  obtain ⟨J,U⟩ := Punctured.Moment.count b t u N k₀
  obtain ⟨ε,q,G⟩ := crowd s f b t u N k₀ a₀ one_pos (J+1)
  refine ⟨ε,q,?_⟩
  intro k i j H S g E l m X Y
  by_contra! V
  have D := norm_pos_iff.mpr (s.no_center k)
  have P : ‖Punctured.Moment.point c k i‖ ≤ T := by
    rwa [Punctured.Moment.point,norm_div,div_le_iff₀ D]
  have Q : dist (Punctured.Moment.point c k j) (Punctured.Moment.point c k i) ≤ ε := by
    rwa [Punctured.Moment.point,Punctured.Moment.point,scale_dist,div_le_iff₀ D]
  exact (Nat.not_succ_le_self J) ((G H S g E V l m P (by simpa using q.le) Q).trans
    (U s S g E P m))
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
