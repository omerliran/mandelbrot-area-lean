module

public import MandelbrotArea.SignedStopIsland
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
# A fixed lane, a finite set of records and a uniquely determined terminal component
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

/-- All choices are fixed before a transverse coordinate or a pair of
witnesses is selected. -/
public structure SignedLane (E : Passage A)
    (f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ)
    (F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1))))
    (B : Layout (Fin (m+1))) (τ : ℂ → Fin (m+1)) (H : ℂ → ℂ)
    (h b₁ N : ℕ) (Y : ℂ → Finset (List C(I,ℂ))) where
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  lift : Recovered x (8*(m+1)) H (E.physical (E.trimmed (roofExceptions F₀))) forward inverse
  choice : ℂ → ℂ → ℂ
  start : ℂ
  marked : start ∈ labels m x
  records : Set (List C(I,ℂ) × Set ℂ)
  valid : records = signedRecords (markSet m x P (8*(m+1))) (rawBad x (8*(m+1))) D h b₁ (Y start)
  finite : records.Finite
  bound : records.ncard ≤ N * 2 ^ (2048 * (h+1))
  cover : ∀ s ∈ E.trimmed (roofExceptions F₀), earlyCode f₀ h b₁ Y (E.leaf s) →
    ∃ c₀ ∈ records, ∃ β, usesRecord E f₀ F₀ choice start c₀ s β
  terminal : ∀ c₀ s r β β',
    usesRecord E f₀ F₀ choice start c₀ s β → usesRecord E f₀ F₀ choice start c₀ r β' →
    let W := B.island (τ (stopMark c₀.1))
    islandAt H W (forward (E.leaf s β)) = islandAt H W (forward (E.leaf r β'))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
