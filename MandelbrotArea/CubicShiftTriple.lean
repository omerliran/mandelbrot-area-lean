module

public import MandelbrotArea.CubicShiftPair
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
# The fourth visit determined by three ordered visits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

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

public theorem triple (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (u : 0 < ε)
    (q : 0 < δ) (E : Small c B T R N (ε/4) δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j n : ℕ} {x : ℂ}, ‖critical k c‖ < d → Shielded c k B →
      i < j → j < n → n ≤ k → ‖x‖ ≤ T → (Moment.visits c k n x R).card ≤ N+1 →
      dist (Moment.point c k i) x ≤ d → dist (Moment.point c k j) x ≤ d →
      dist (Moment.point c k n) x ≤ d → cost c k i < ε ∧ cost c k j < ε ∧ cost c k n < ε := by
  obtain ⟨η,H,Y⟩ := floor b t p (N+1)
  have y : 1 ≤ T+1 := by linarith
  obtain ⟨D,g,F⟩ := uniform s f b y H (show 0 < ε/4 by positivity)
  let r := min (min 1 (R/2)) (min δ (D/2))
  have a : 0 < r := by unfold r; positivity
  have A : r ≤ min 1 (R/2) := min_le_left ..
  have U : r ≤ 1 := A.trans (min_le_left ..)
  have V : r ≤ R := (A.trans (min_le_right ..)).trans (half_le_self p.le)
  have W : r ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have Q : 2*r ≤ D := by linarith only [show r ≤ D/2 from
    (min_le_right ..).trans (min_le_right ..)]
  obtain ⟨M,Z,G⟩ := Surgery.FlightWindow.source b
  obtain ⟨γ,o,L⟩ := Duo.follows y Z H (half_pos a)
  let d := min (r/2) (γ/2)
  have d₀ : 0 < d := lt_min (half_pos a) (half_pos o)
  have d₁ : d ≤ r/2 := min_le_left ..
  have d₂ := d₁.trans (half_le_self a.le)
  refine ⟨d,d₀,?_⟩
  intro k i j n x v h I J K X m P S T₀
  have C := Y s h K X m
  have B₁ : i ∈ Moment.visits c k n x r := mem_visits.mpr ⟨by omega,P.trans d₂⟩
  have B₂ : j ∈ Moment.visits c k n x r := mem_visits.mpr ⟨J.le,S.trans d₂⟩
  have B₃ : n ∈ Moment.visits c k n x r := mem_visits.mpr ⟨le_rfl,T₀.trans d₂⟩
  have α := C _ (Duo.smaller A B₁)
  have β := C _ (Duo.smaller A B₂)
  have O : dist (Moment.point c k i) (Moment.point c k j) ≤ γ :=
    (dist_triangle_right _ _ x).trans (by linarith only [P,S,show d ≤ γ/2 from min_le_right ..])
  have L₀ := L (G s h (norm_nonneg _)) J.le K β
    (post_size B₂ X U) (post_size B₃ X U) O
  have B₄ : n-j+i ∈ Moment.visits c k n x r :=
    mem_visits.mpr ⟨by omega,(dist_triangle _ (Moment.point c k n) _).trans
      (by linarith only [L₀,T₀,d₁])⟩
  have χ := C _ (Duo.smaller A B₄)
  have O₀ := F h (close_pair I K B₁ B₂ X U Q α)
    (close_pair (by omega) K B₁ B₄ X U Q (norm_nonneg _))
    (close_pair (by omega) K B₄ B₃ X U Q χ) (by omega)
  have P₀ := previous (shrink E W) (v.trans_le d₂) h X V K m B₃ I J B₁ B₂
  have P₁ := previous (shrink E W) (v.trans_le d₂) h X V K m B₃
    (by omega) (by omega) B₁ B₄
  exact ⟨P₀.1.trans (by linarith),P₀.2.trans (by linarith),add_cost s P₀.1 P₀.2 P₁.2 O₀⟩
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
