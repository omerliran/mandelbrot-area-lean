module

public import MandelbrotArea.StripTraceMain
public import MandelbrotArea.CoverMetricStrip
public import MandelbrotArea.StripFluxPull
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Area weights for regular maps of the strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {V : ℂ → ℝ} {F : Λ → ℂ → ℂ}
  {A D : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {z y : ℂ}

/-- A regular map out of the open strip. Several strip points can
have the same physical image. -/
public structure StripMap (H : ℂ → ℂ) : Prop where
  reg : AnalyticOnNhd ℂ H (band 1)
  ne : ∀ z ∈ band 1, deriv H z ≠ 0

/-- Real area Jacobian on the strip and zero elsewhere. -/
@[expose] public def stripJac (H : ℂ → ℂ) (z : ℂ) : ℝ :=
  if z ∈ band 1 then ‖deriv H z‖ ^ 2 else 0

@[expose] public def stripWeight (H : ℂ → ℂ) (z : ℂ) : ℝ := (stripJac H z)⁻¹

/-- Pushforward area can be bounded using this measure in strip coordinates. -/
@[expose] public def stripMeasure (H : ℂ → ℂ) (D : Set ℂ) : Measure ℂ :=
  (volume.restrict D).withDensity (fun z => ENNReal.ofReal (stripJac H z))

public theorem stripJac_in (H : ℂ → ℂ) (p : z ∈ band 1) :
    stripJac H z = ‖deriv H z‖ ^ 2 := ite_eq_left p

public theorem stripJac_nonneg (H : ℂ → ℂ) (z : ℂ) : 0 ≤ stripJac H z := by
  unfold stripJac
  split
  · exact sq_nonneg _
  exact le_rfl

public theorem stripWeight_nonneg (H : ℂ → ℂ) (z : ℂ) : 0 ≤ stripWeight H z :=
  inv_nonneg.mpr (stripJac_nonneg H z)

public theorem StripMap.positive (h : StripMap H) (p : z ∈ band 1) :
    0 < stripJac H z := by
  rw [stripJac_in _ p]
  exact sq_pos_of_pos (norm_pos_iff.mpr (h.ne _ p))

public theorem StripMap.cancel (h : StripMap H) (p : z ∈ band 1) :
    stripWeight H z * stripJac H z = 1 := inv_mul_cancel₀ (h.positive p).ne'

public theorem Side.physical_map (X : Side S) (a : AnalyticOnNhd ℂ G disk)
    (e : ∀ z ∈ disk, deriv G z ≠ 0) : StripMap (G ∘ X.lift) :=
  let h := X.physical_regular a e
  ⟨h.1,h.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
