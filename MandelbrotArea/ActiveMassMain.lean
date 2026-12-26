module

public import MandelbrotArea.ActiveMassBound
public import MandelbrotArea.ActiveMassTotal
public import MandelbrotArea.ActiveMassWidth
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
# One common density at the multiplicity bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b x z : ℂ} {M Z K W : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s r t y β β' : ℝ}
  {ω ω' ξ : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {T : Finset (List C(I,ℂ))} {h b₁ d j m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))}
  {ι : DiskFrames (markSet m x P j) D χ}
  {Q : ∀ b ∈ markSet m x P j, DiskRoof (D b) Z}
  {H U J : ℂ → ℂ} {ρ : ℝ}
  {c₀ : List C(I,ℂ) × Set ℂ}
  {f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ}
  {F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1)))}
  {τ : ℂ → Fin (m+1)} {N : ℕ}
  {δ₀ : ℝ} {R : ℝ}

  {α : ℝ} {L : ℝ → ℂ} {i u : Fin (m+1)}
  {η : C(I,ℂ)} {ν ζ : I → ℂ} {γ ρ₀ ξ₀ : C(I,ℂ)}
  {Q₀ : ℂ → ℂ} {r₀ : ℝ} {J₀ : Set ℝ}
open Visits.Rescaling.Span
variable {Z₀ T₀ K₀ : Set ℂ}
variable [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}

/-- Choose the strip lifts and one physical density for every active
sheet, every target and every arrival rank in the signed layout.
The cost uses only the local multiplicity and the total width. -/
public theorem SignedLayout.active_charge (w : SignedLayout A B x P ψ φ s₀ G k)
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (h : ℕ) (r : ℝ) (b₂ : ∀ i, B.width i ≤ r) :
    ∃ g : ∀ i, AnchoredBand B i x (8*(m+1)) w.proj w.radius,
    ∃ ρ, StripCost ρ (((m+1 : ℕ):ℝ) * ((((4*h+5)*256 : ℕ):ℝ)*(2*r))) ∧
      ∀ i, (g i).pays A h ρ := by
  have m₀ := v.raw_misses d₀
  have a₀ (i : Fin (m+1)) : Nonempty (AnchoredBand B i x (8*(m+1)) w.proj w.radius) := by
    obtain ⟨_,_,t⟩ := w.aux.room v d₀ i
    exact anchoredBand_exists t w.aux.pos w.aux.post w.aux.proj m₀
  let g := fun i => Classical.choice (a₀ i)
  obtain ⟨κ,t,Φ,e⟩ := sheetIndex_exists m₀
  let _ : Fintype κ := t
  refine ⟨g,?_⟩
  have t₀ (i : Fin (m+1)) : ∃ ρ, StripCost ρ ((((4*h+5)*256 : ℕ):ℝ)*(2*B.width i)) ∧
      (g i).pays A h ρ := by
    obtain ⟨f,p,q⟩ := e.strip_family m₀ i
    exact (g i).pay f A h m₀ q fun z t =>
      SignedLayout.active_card (w := w) (h := h) (z := z) v d₀ (g i) _ (p z t)
  simpa only [Fintype.card_fin] using pay_all g A h ((4*h+5)*256) r b₂ t₀

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
