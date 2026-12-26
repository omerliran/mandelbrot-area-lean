module

public import MandelbrotArea.StripBudgetSpectrum
public import MandelbrotArea.StripBudgetOpen
public import MandelbrotArea.StripBudgetBound
public import MandelbrotArea.StripBudgetImage
public import MandelbrotArea.StripBudgetMeasure
public import MandelbrotArea.StripBudgetLayer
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
# The physical area budget by superlevels without injectivity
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

/-- The projected hyperbolic metric bounds the whole family over
each physical point, regardless of the number of witnesses. -/
public theorem stripValues_bdd (h : ∀ i, StripMap (F i)) (s : A ⊆ band 1)
    (X : Side S) (c : Differentiable ℂ Q)
    (e : ∀ i z, z ∈ band 1 → Q (F i z) = X.chart z) (y : ℂ) :
    BddAbove (stripValues F A y) := by
  refine ⟨(density S.proj (Q y) * ‖deriv Q y‖ / π)^2,?_⟩
  rintro _ (rfl|⟨i,z,m,rfl,rfl⟩)
  · exact sq_nonneg _
  exact (h i).physical_bound X c (e i) (s m)

public theorem stripSup_lower (h : ∀ i, StripMap (F i)) (o : IsOpen A)
    (s : A ⊆ band 1) (b : ∀ y, BddAbove (stripValues F A y)) :
    LowerSemicontinuous (stripSup F A) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun t => ?_
  rcases lt_or_ge t 0 with p|p
  · have a : stripSup F A ⁻¹' Ioi t = univ :=
      eq_univ_of_forall fun y => p.trans_le (stripSup_nonneg b y)
    rw [a]
    exact isOpen_univ
  have a : stripSup F A ⁻¹' Ioi t = ⋃ i, F i '' (A ∩ {z | t < stripWeight (F i) z}) := by
    apply Subset.antisymm
    · exact CoversStrip.level (D := A) (fun i z m => ⟨i,z,m,rfl,le_rfl⟩) p
    apply iUnion_subset
    rintro i _ ⟨z,⟨m,k⟩,rfl⟩
    exact lt_of_lt_of_le k (stripWeight_le_sup b i m)
  rw [a]
  exact isOpen_iUnion fun i => (h i).open_level o s t

/-- The area cost is at most the flat area of the accounting domain
times the number of charts. Global injectivity is not required. -/
public theorem CoversStrip.budget [Fintype Λ] (r : CoversStrip F A D)
    (h : ∀ i, StripMap (F i)) (o : IsOpen A) (s : A ⊆ band 1)
    (b : ∀ y, BddAbove (stripValues F A y))
    (m : MeasurableSet D) (l : D ⊆ band 1) :
    (∫⁻ y, ENNReal.ofReal (stripSup F A y)) ≤ Fintype.card Λ * volume D := by
  have v (i) := (h i).weight_meas
  have bound (t : ℝ) (p : 0 < t) :
      volume {y | t < stripSup F A y} ≤
      ∑ i, stripMeasure (F i) D {z | t < stripWeight (F i) z} := by
    refine ((measure_mono (r.level p.le)).trans (measure_iUnion_fintype_le _ _)).trans ?_
    exact Finset.sum_le_sum fun i _ =>
      (h i).image_le m l (measurableSet_lt measurable_const (v i))
  refine (finite_layer_bound (μ := fun i => stripMeasure (F i) D)
    (stripSup_lower h o s b).measurable (stripSup_nonneg b) v
    (fun i => stripWeight_nonneg _) bound).trans_eq ?_
  calc
    _ = ∑ _ : Λ, volume D :=
      Finset.sum_congr rfl fun i _ => (h i).weight_integral m l
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
