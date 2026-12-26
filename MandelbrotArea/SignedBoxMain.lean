module

public import MandelbrotArea.SignedBoxLayout
public import MandelbrotArea.SignedBoxRadius
public import MandelbrotArea.SignedBoxMass
public import MandelbrotArea.SignedBoxOrigin
public import MandelbrotArea.SignedBoxPost
public import MandelbrotArea.SignedBoxVisit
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
# Retain the full early mass in one common punctured cover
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

/-- All the transverse mass forced by the early stopping argument
survives passage to the common auxiliary cover. -/
public theorem FitsStages.signed_layout (fit : FitsStages δ b₀ δ₀ (1/100))
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P) (p : 2 ≤ m)
    (g : AtStage B x ψ φ s₀ G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) :
    ∃ A : Layout (Fin (m+1)), ∃ _ : Fintype (Lane A),
      Nonempty (SignedLayout A B x P ψ φ s₀ G k) := by
  obtain ⟨A,u,e,l,D,χ,f,v,y⟩ := fit.early_mass d p g c
  obtain ⟨R,H,q⟩ := auxCover_exists A B x (8*(m+1))
  obtain ⟨τ,s⟩ := v.target g
  obtain ⟨F⟩ := f.roofs (Subset.refl _) (rawBad_finite x (8*(m+1)))
  have j := roofExceptions_finite F (d.cycle.count d.pos _).1 (rawBad_finite _ _)
  refine ⟨A,l,⟨⟨u,e,D,χ,f,v,F,j,τ,s,R,H,q,?_⟩⟩⟩
  intro h p
  obtain ⟨Y,b,m⟩ := y h p
  refine ⟨Y,⟨fun a => Classical.choice (a.signed d v u e f F q.proj q.pos q.post
    ((q.boxes a).mono_right ball_subset_closedBall) (τ := τ) (B := B)
    (fun _ w => (s _ w).2) (fun i => (q.islands i).trans ball_subset_closedBall)
    h (visitLimit (2^8) h) b)⟩,?_⟩
  intro i
  rw [A.trimmed_mass j]
  exact m i

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
