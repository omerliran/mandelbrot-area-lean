module

public import MandelbrotArea.AnchoredBandMain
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
# Pointwise bound on the number of active sheets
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
  {κ : Type} [Fintype κ] {w₀ : ℂ}

/-- At a fixed coordinate all active sheets use one point of the
auxiliary disk and one attached component. -/
public theorem SignedLayout.active_bound
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (g : AnchoredBand B i x (8*(m+1)) w.proj w.radius)
    (f : κ → ℂ → ℂ) (p : Injective fun j => f j z)
    (l : ∀ j, z ∈ g.active A h (f j)) :
    Fintype.card κ ≤ (4*h+5)*256 := by
  cases isEmpty_or_nonempty κ with
  | inl => simp
  | inr =>
    obtain ⟨T,_,a₀⟩ := g.shared l
    choose L p₀ c₀ using a₀
    exact SignedLayout.count_buffered (w := w) v d₀ L _ p p₀ c₀

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
