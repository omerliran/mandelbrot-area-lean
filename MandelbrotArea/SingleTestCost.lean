module

public import MandelbrotArea.SingleTestBasic

/-!
# Finite physical cost of a strip family

Finite flat area of the accounting domain makes the common squared
density integrable and gives the corresponding bound on its integral.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal

variable {Λ : Type} {F : Λ → ℂ → ℂ} {A D : Set ℂ}

public theorem CoversStrip.cost [Fintype Λ] (r : CoversStrip F A D)
    (h : ∀ i, StripMap (F i)) (o : IsOpen A) (s : A ⊆ band 1)
    (b : ∀ y, BddAbove (stripValues F A y))
    (m : MeasurableSet D) (l : D ⊆ band 1) (n : volume D ≠ ⊤) :
    StripCost (stripSup F A) ((Fintype.card Λ : ℝ) * volume.real D) := by
  have v := (stripSup_lower h o s b).measurable
  have p : 0 ≤ᵐ[volume] stripSup F A := Eventually.of_forall (stripSup_nonneg b)
  have e := r.budget h o s b m l
  have f := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card Λ)) n
  refine ⟨stripSup_nonneg b,v,?_,?_⟩
  · exact (lintegral_ofReal_ne_top_iff_integrable v.aestronglyMeasurable p).mp
      (ne_top_of_le_ne_top f e)
  · rw [integral_eq_lintegral_of_nonneg_ae p v.aestronglyMeasurable]
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Measure.real_def] using
      ENNReal.toReal_mono f e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
