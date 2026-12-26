module

public import MandelbrotArea.RawSheetBasic

/-!
# Regularity and local injectivity of a sheet of the raw iterate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x z : ℂ} {U : Set ℂ} {P F : ℂ → ℂ} {n : ℕ}

public theorem RawSheet.regular (d : RawSheet x n P F) (q : Projection U P)
    (o : IsOpen U) (i : z ∈ disk) : deriv F z ≠ 0 := by
  have e : P =ᶠ[𝓝 z] (quad x)^[n] ∘ F :=
    (open_disk.eventually_mem i).mono fun w h => (d.over w h).symm
  intro h
  apply q.reg o i
  rw [e.deriv_eq, deriv_comp z (iterate_entire x n (F z) (mem_univ _)).differentiableAt
    (d.analytic z i).differentiableAt, h, mul_zero]

public theorem RawSheet.local_inj (d : RawSheet x n P F) (q : Projection U P)
    (o : IsOpen U) (i : z ∈ disk) : ∃ W ∈ 𝓝 z, InjOn F W := by
  obtain ⟨W,h,j⟩ := q.local_inj o i
  refine ⟨W ∩ disk,inter_mem h (open_disk.mem_nhds i),?_⟩
  intro a ha b hb e
  apply j ha.1 hb.1
  rw [← d.over a ha.2, ← d.over b hb.2, e]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
