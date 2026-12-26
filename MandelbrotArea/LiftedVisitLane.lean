module

public import MandelbrotArea.LiftedVisitBasic

/-!
# Lanes in a signed layout and uniqueness of a first arrival
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {E : Passage A} {J : Set ℝ}
  {F G : ℂ → ℂ} {T : Set ℂ} {x : ℂ} {s t r : ℝ}

public theorem SignedLayout.lifted_lane {m k j : ℕ}
    {S T : Layout (Fin (m+1))} [Fintype (Lane S)]
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (w : SignedLayout S T x L ψ φ s₀ Z k)
    (g : AtStage T x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L)
    {H : Passage S} (c : Recovered x (8*(m+1)) w.proj (H.physical J) G F)
    (o : IsOpen J) (l : J ⊆ H.baseInterval) (b₁ : s ∈ J) :
    ∃ i Y, LiftedLane H T x (8*(m+1)) (punctured (rawPost x (8*(m+1))) w.radius)
      w.proj G F J i Y := by
  obtain ⟨i,Y,start⟩ := w.start_island g d c (l b₁)
  exact ⟨i,Y,w.punctured_layout g d,w.stage.disjoint_islands d,c,o,l,start⟩

public theorem FirstOn.unique (h : FirstOn E G J T s t) (k : FirstOn E G J T s r) : t = r :=
  le_antisymm (le_of_not_gt fun e => h.before r ⟨k.time.1.le,e⟩ k.stop)
    (le_of_not_gt fun e => k.before t ⟨h.time.1.le,e⟩ h.stop)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
