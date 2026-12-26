module

public import MandelbrotArea.VisitPoolBasic

/-!
# The lifted lane and record bound for a signed layout
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ} {s t : ℝ} {h m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))} {Y : ℂ → Finset (List C(I,ℂ))}
  {c₀ : List C(I,ℂ) × Set ℂ}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}

public theorem SignedLayout.record_lane
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (z₀ : w.Data l₀ h Y)
    (j₀ : usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀ s t) :
    ∃ i W, LiftedLane l₀.rep B x (8*(m+1))
      (punctured (rawPost x (8*(m+1))) w.radius) w.proj z₀.forward z₀.inverse
      (l₀.rep.trimmed (roofExceptions w.roof)) i W :=
  w.lifted_lane v d₀ z₀.lift (l₀.rep.trimmed_open w.excluded)
    (fun _ a => Passage.trimmed_base a) j₀.good

public theorem SignedLayout.record_bound (z₀ : w.Data l₀ h Y) :
    z₀.records.ncard ≤ signedLimit h :=
  z₀.bound

end MandelbrotArea.Periods.Renorm.Coverage.Surface
