module

public import MandelbrotArea.CubicWindowExtend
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
# Weighted derivative bounds past the shielded horizon
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace WindowLaw

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}


open Ordered Ordered.Flatness

public lemma visits (s : InfiniteReturns c) (t : 0 < T)
    (v : ‖critical l c‖ ≤ T*‖critical k c‖) :
    Moment.visits c l j (Moment.point c l i) (R/T) ⊆
      Moment.visits c k j (Moment.point c k i) R := by
  intro n h
  obtain ⟨a,w⟩ := mem_visits.mp h
  rw [Moment.point,Moment.point,Duration.scale_dist,
    div_le_div_iff₀ (norm_pos_iff.mpr (s.no_center _)) t] at w
  refine mem_visits.mpr ⟨a,?_⟩
  rw [Moment.point,Moment.point,Duration.scale_dist,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))]
  have P : 0 ≤ R := nonneg_of_mul_nonneg_left
    ((mul_nonneg dist_nonneg t.le).trans w) (norm_pos_iff.mpr (s.no_center l))
  apply le_of_mul_le_mul_right _ t
  exact w.trans ((mul_le_mul_of_nonneg_left v P).trans_eq (by ring))

/-- A common bound for a whole extended prefix, with constants
chosen before the target error and before the marked times. -/
public theorem beyond (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m N : ℕ) (p : 0 < R) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
      ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η d →
        (Moment.visits c k j (Moment.point c k i) R).card ≤ N →
        ∃ l ≥ k + m*(k+1-i), ‖critical k c‖ ≤ A*‖critical l c‖ ∧
          ∃ P : ℝ, 0 < P ∧ proximity c j * P ≤ ε ∧ Flatness.Bounds c l P := by
  obtain ⟨A,C,r,g,h,a,F⟩ := extend b t e m
  have u := one_pos.trans_le g
  have v : 0 < T+1 := by linarith
  refine ⟨A,g,?_⟩
  intro ε w
  obtain ⟨d,y,H⟩ := throughout s f h (one_le_mul_of_one_le_of_one_le t g)
    (div_pos p v) N w
  refine ⟨min r (d/A),by positivity,?_⟩
  intro k i j W J Y
  obtain ⟨l,L,S,E,G⟩ := F s W (J.relax (min_le_left ..))
  have Q := J.retarget (norm_pos_iff.mpr (s.no_center k)) (norm_pos_iff.mpr (s.no_center l))
    ((Nat.le_add_right _ _).trans L) (zero_le_one.trans t) (by positivity) G
  have U := Q.gap.trans ((le_div_iff₀ u).mp (min_le_right ..))
  exact ⟨l,L,G,H S ⟨Q.first,Q.last,Q.bounded,(dist_self _).le.trans y.le,U⟩
    ((Finset.card_le_card (visits s v E)).trans Y)⟩
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
