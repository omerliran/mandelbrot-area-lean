module

public import MandelbrotArea.CubicRateCoverage
public import MandelbrotArea.RimReturnPlaneFlatSmall
public import MandelbrotArea.RimReturnPlaneMotionGain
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
# Weighted estimates for the whole interval in the second visit's units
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

/-- Even when the second visit is far before the end of the
prefix, its parameter scale can be used throughout the prefix. -/
public theorem distance (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < α) (r : α < 1) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η d →
      ∀ n ≤ k + m*(k+1-i), α*proximity c j ≤ proximity c n := by
  by_contra! F
  let y := fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)
  choose K I J H X V Y Z using fun n : ℕ ↦ F (y n) (by unfold y; positivity)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have Q : Tendsto y (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have W : Shift.Near L c K I J B T η := by
    intro x z
    filter_upwards [Q.eventually (gt_mem_nhds z)] with i h
    exact ⟨H i,(X i).relax h.le⟩
  obtain ⟨n,l⟩ := (second_distance L s b t e W f m a r).exists
  exact (Z n).not_ge (l _ (Y n))

/-- Convert any bounded-count collision to the uniform scale
of its second visit with no condition on how late the visits are. -/
public theorem throughout (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (N : ℕ) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ} {x : ℂ}, Shielded c k B →
      Hit c k i j x T d → (Moment.visits c k j x R).card ≤ N →
      ∃ P : ℝ, 0 < P ∧ proximity c j * P ≤ ε ∧ Flatness.Bounds c k P := by
  have u : 1 ≤ T+1 := by linarith
  obtain ⟨r,η,M,q,a,F⟩ := Ordered.prefix_floor b u (half_pos p) N
  obtain ⟨l,v,G⟩ := distance s f b u a (by norm_num : (0:ℝ)<1/2) (by norm_num) 0
  obtain ⟨y,z,H⟩ := Flatness.cluster_small s f b t N (lt_min p one_pos)
    (min_le_right ..) (half_pos e)
  let d := min (min 1 y) (min (R/2) (l/2))
  have D : 0 < d := by unfold d; positivity
  have A : d ≤ R/2 := (min_le_right ..).trans (min_le_left ..)
  have B₀ : d ≤ l/2 := (min_le_right ..).trans (min_le_right ..)
  have C : d ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have U : d ≤ y := (min_le_left ..).trans (min_le_right ..)
  refine ⟨d,D,?_⟩
  intro k i j x g J Y
  obtain ⟨I,J,E,W,X⟩ := J
  have O := post_size (mem_visits.mpr ⟨I.le,W⟩) E C
  have K : Moment.visits c k i (Moment.point c k i) (R/2) ⊆ Moment.visits c k j x R := by
    intro n h
    obtain ⟨o,h⟩ := mem_visits.mp h
    exact mem_visits.mpr ⟨o.trans I.le,(dist_triangle _ (Moment.point c k i) _).trans
      (by linarith only [h,W,A])⟩
  have T₀ := I.le.trans J
  have S := (F s g T₀ O ((Finset.card_le_card K).trans Y)).2 i
    (mem_visits.mpr ⟨T₀,(dist_self _).le.trans q.le⟩)
  have L := G g (show Revisit c k i j (T+1) η l from
    ⟨I,J,S,O,post_size (mem_visits.mpr ⟨J,X⟩) E C,
      (dist_triangle_right _ _ x).trans (by linarith only [X,W,B₀])⟩) k (by simp)
  obtain ⟨P,V,Q,Z⟩ := H g (show Hit c k i j x T y from ⟨I,J,E,W.trans U,X.trans U⟩)
    ((Finset.card_le_card (Duo.smaller (min_le_left ..))).trans Y)
  exact ⟨P,V,by linarith only [Q,mul_le_mul_of_nonneg_right L V.le],Z⟩
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
