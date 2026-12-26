module

public import MandelbrotArea.StartIslandFoot
public import MandelbrotArea.StartIslandAvoid
public import MandelbrotArea.StartIslandSide
public import MandelbrotArea.StartIslandTarget
public import MandelbrotArea.StartIslandConstruct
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

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entry at the actual starting primary of a retained lane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}

/-- A single start is available for every lifted lane with a
nonempty bottom, including after changing the inverse sheet. -/
public theorem SignedLayout.start_island {m k j : ℕ}
    {S T : Layout (Fin (m+1))} [Fintype (Lane S)]
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (w : SignedLayout S T x L ψ φ s₀ Z k)
    (g : AtStage T x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L)
    {H : Passage S} (c : Recovered x (8*(m+1)) w.proj (H.physical J) G F)
    (l : s ∈ H.baseInterval) :
    ∃ i Y, StartIsland H T x (8*(m+1)) w.proj G F i Y := by
  obtain ⟨i,p⟩ := H.foot_rim
  obtain ⟨m₀,m₁,m₂,m₃⟩ := w.primary_target g d i
  have h : ∀ t ∈ H.baseInterval, w.proj (H.foot G t) ∈ frontier (T.island i) := by
    intro t b
    change w.proj (G (H.leaf t 0)) ∈ frontier (T.island i)
    rw [c.lift.proj _ (H.floor_physical J ⟨t,b,rfl⟩)]
    exact m₃ (p t b)
  have v : ∀ t ∈ H.baseInterval, w.proj (H.foot G t) ∈ T.island i :=
    fun t b => (T.closedChart i).compact.isClosed.frontier_subset (h t b)
  have k : H.foot G s ∈ overIsland w.proj (T.island i) := ⟨c.foot_into l,v s l⟩
  exact ⟨i,_,c.start_at w.frames.layer (d.cycle.count d.pos _).1 (w.layer.final_exterior g)
    m₀ m₁ m₂ (c.foot_component (B := T) (i := i) v l) (Layout.lifted_contains k)
    (fun t b => (h t b).2) l
    ((S.closedChart i).compact.isClosed.frontier_subset (p s l))⟩

/-- For flanks stopping on a different lifted component, the
physical-side condition follows from the initial rim geometry. -/
public theorem StartIsland.enter [Finite Idx] (h : StartIsland E B x n P G F i Y)
    (d : Recovered x n P (E.physical J) G F) (q : PuncturedLayout B U P)
    (r : Pairwise (fun i j => Disjoint (A.island i) (A.island j)))
    (m : J ⊆ E.baseInterval) (f : Flanks E G J T α β u v)
    (k : Encloses E G F J T K α β u v) (a₀ : Disjoint T Y)
    (j : s ∈ J) (w : s ∈ Ioo α β) (p : t ∈ Ioc (0:ℝ) 1)
    (z₀ : Disjoint (E.rise G s '' Icc 0 t) T) :
    E.rise G s '' Ioc 0 t ⊆ addedRegion K := by
  refine k.enters s j w t p z₀ (h.side d q r k.compact k.inside ?_ (m j))
  intro z b₁ l
  rcases k.covered b₁ with (e|e)|⟨a,b,rfl⟩
  · exact h.short d m f e l
  · exact (disjoint_left.mp a₀ e l).elim
  exact h.rim a (f.base m b)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
