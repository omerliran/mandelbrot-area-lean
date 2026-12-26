module

public import MandelbrotArea.StripFamilyIndex
public import MandelbrotArea.StripFamilyEval
public import MandelbrotArea.StripFamilyMap
public import MandelbrotArea.StripFamilyCost
public import MandelbrotArea.StripFamilyUnique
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
# Covering all physical strip charts with one finite family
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
  {Φ : ι → ℂ → ℂ} {ρ : ℂ → ℝ} {U₀ : Set ℂ}

/-- The canonical finite family is separated at every point of the
band. Every strip sheet agrees with one member on the whole band. -/
public theorem SheetIndex.strip_family (d : SheetIndex B x n Φ)
    (m₀ : Disjoint B.region (rawPost x n)) (i : Idx) :
    let L := fun j => Φ j ∘ (B.side i).lift
    (∀ j, OverStrip B i x n (L j)) ∧
    (∀ z ∈ band 1, Injective fun j => L j z) ∧
    ∀ F, OverStrip B i x n F → ∀ z ∈ band 1, ∃ j, L j z = F z := by
  intro L
  refine ⟨d.over_strip m₀ i,fun z l => d.inject m₀ ((B.side i).into l),?_⟩
  intro F p₀ z k
  exact d.reaches m₀ ((B.side i).into k) ((p₀.over z k).trans ((B.side i).cover k))

/-- A single strip sheet pays only for its own active set. -/
public theorem OverStrip.active_cost (d : OverStrip B i x n F)
    (g : AnchoredBand B i x n P R) (A : Layout Idx) (h : ℕ) :
    ∃ ρ, StripCost ρ (volume.real (g.active A h F)) ∧
      ∀ z ∈ g.active A h F, stripWeight F z ≤ ρ (F z) := by
  have l : g.active A h F ⊆ B.testWindow i := fun _ j => j.1
  exact d.cost (g.active_open A h d.map.reg.continuousOn d.over)
    (fun _ j => (l j).1) (measure_ne_top_of_subset l (B.window_volume i).1)

/-- A bound verified on the finite family also holds on arbitrary
ordinary sheets, including ones chosen after period translation. -/
public theorem OverStrip.transfer_active (g : AnchoredBand B i x n P R)
    (A : Layout Idx) (h : ℕ) (m₀ : Disjoint B.region (rawPost x n))
    (l : ∀ j, OverStrip B i x n (Φ j))
    (p₀ : ∀ F, OverStrip B i x n F → ∀ z ∈ band 1, ∃ j, Φ j z = F z)
    (e : ∀ j, ∀ z ∈ g.active A h (Φ j), stripWeight (Φ j) z ≤ ρ (Φ j z))
    (d : OverStrip B i x n F) (k : z ∈ g.active A h F) :
    stripWeight F z ≤ ρ (F z) := by
  have b₀ := k.1.1
  obtain ⟨j,r₀⟩ := p₀ F d z b₀
  have t₀ := (l j).equal d m₀ b₀ r₀
  rw [← (l j).active_eq d m₀ b₀ r₀ g] at k
  rw [← stripWeight_eqOn b₀ t₀,← r₀]
  exact e j z k

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
