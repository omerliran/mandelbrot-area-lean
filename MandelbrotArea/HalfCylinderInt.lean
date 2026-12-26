module

public import MandelbrotArea.HalfCylinderBasic
import Mathlib.Algebra.Ring.Periodic

/-!
# Integer periods of the projection on the full strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {P g u : ℂ → ℂ} {z L₀ R₀ : ℂ} {ε η k : ℝ}

public theorem band_translate (a : z ∈ band η) (n : ℤ) (p : ℝ) :
    z + (n:ℂ)*(p:ℂ) ∈ band η := by
  simpa only [Complex.ofReal_mul,Complex.ofReal_intCast] using
    (band_shift z (n*p) η).mpr a

public theorem Circuit.project_int (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : z ∈ band 1) (n : ℤ) :
    projectStrip P L₀ R₀ (z + (n:ℂ)*(stride k:ℂ)) = projectStrip P L₀ R₀ z := by
  have h : Periodic (fun m : ℤ ↦ projectStrip P L₀ R₀ (z + (m:ℂ)*(stride k:ℂ))) 1 := by
    intro m
    simp only [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
    exact d.project_step p₀ (band_translate a m _)
  simpa using h.int_mul_eq n

end MandelbrotArea.Periods.Renorm.Coverage.Surface
