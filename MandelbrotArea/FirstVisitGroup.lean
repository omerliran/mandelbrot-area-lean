module

public import MandelbrotArea.FirstVisitBasic

/-!
# Bounding all prefixes ending early on one lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U T Y : Set ℂ} {x : ℂ} {n h : ℕ} {i : Idx} {s t u : ℝ}

public theorem LiftedLane.early_pool [Finite Idx] (d : LiftedLane E B x n U P G F J i Y)
    (p₀ : T ∈ B.lifted P) (h : ℕ) :
    let V := E.prefixPool B P G (EarlyHit E B P G J h T)
    V.Finite ∧ V.ncard ≤ 2*(h+1) :=
  d.prefix_pool (r₁ := EarlyHit E B P G J h T) p₀
    (fun _ _ a => a.first) (fun _ _ a => ⟨a.finite,a.small⟩)

public theorem EarlyHit.time_unique (a₀ : EarlyHit E B P G J h T s t)
    (a₁ : EarlyHit E B P G J h T s u) : t = u :=
  a₀.first.unique a₁.first

end MandelbrotArea.Periods.Renorm.Coverage.Surface
