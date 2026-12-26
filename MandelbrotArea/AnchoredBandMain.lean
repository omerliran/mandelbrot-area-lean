module

public import MandelbrotArea.AnchoredBandExists
public import MandelbrotArea.AnchoredBandWithin
public import MandelbrotArea.AnchoredBandWindow
public import MandelbrotArea.AnchoredBandUnique
public import MandelbrotArea.AnchoredBandOpen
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
# Opening the active set of an ordinary strip sheet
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
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}

/-- The active set is open for any continuous ordinary strip sheet.
On a fixed patch the two forward lifts project to the same point,
so the equality at its witness persists in a neighborhood. -/
public theorem AnchoredBand.active_open (g : AnchoredBand B i x n P R)
    (A : Layout Idx) (h : ℕ) (k : ContinuousOn F (band 1))
    (q₀ : ∀ z ∈ band 1, (quad x)^[n] (F z) = B.strip i z) :
    IsOpen (g.active A h F) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨l,p₀,T,a₀,d,e,b₀⟩
  let W := {u ∈ B.testWindow i | B.strip i u ∈ ball (0:ℂ) R ∧ F u ∈ d.patch}
  have sub : W ⊆ band 1 := fun _ v => v.1.1
  have o : IsOpen W := d.within k (B.window_open i)
  have m : ContinuousOn (d.G ∘ F) W := d.cont.comp (k.mono sub) (fun _ v => v.2.2)
  have eq : EqOn (P ∘ (d.G ∘ F)) (P ∘ g.Γ) W := by
    intro u v
    exact (d.project v.2.2).trans ((q₀ _ (sub v)).trans (g.project (sub v) v.2.1).symm)
  have r₀ := g.proj.match_open (punctured_open _ _ (rawPost_finite _ _)) o m
    (g.lift.cont.mono sub) (g.lift.into.mono_left sub) eq
  refine mem_of_superset (r₀.mem_nhds (show z ∈ _ from ⟨⟨l,p₀,e⟩,b₀⟩)) ?_
  exact fun _ v => ⟨v.1.1,v.1.2.1,T,a₀,d,v.1.2.2,v.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
