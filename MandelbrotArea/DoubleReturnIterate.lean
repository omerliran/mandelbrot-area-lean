module

public import MandelbrotArea.DoubleReturnBasic

/-!
# Advancing a lifted strip and its limiting island together
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {h : ℝ} {S : Layout (Fin (m+1))}
  {K : Set ℂ} {H g : ℂ → ℂ}

public theorem ReturnStrip.advance (d : ReturnStrip S x K h H g) (i : ℕ) :
    Approaches ((quad x)^[i] ∘ g) ((quad x)^[i] '' K) ∧
      AnalyticOnNhd ℂ ((quad x)^[i] ∘ g) (band 1) := by
  constructor
  · intro V o sub
    exact d.near _ (o.preimage (raw_cont x i)) (fun _ k => sub (mem_image_of_mem _ k))
  intro z hz
  exact (iterate_entire x i (g z) (mem_univ _)).comp (d.over.map.reg z hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
