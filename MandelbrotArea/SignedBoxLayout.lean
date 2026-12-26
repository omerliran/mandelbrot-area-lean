module

public import MandelbrotArea.SignedBoxBasic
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
# Shared choices for all lanes and stopping counts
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

/-- One auxiliary projection and one system of physical disks for
every lane and every stopping count. The lifts may be chosen afresh
for each count, but are fixed throughout the corresponding estimate. -/
public structure SignedLayout (A B : Layout (Fin (m+1))) [Fintype (Lane A)]
    (x : ℂ) (P : ℂ ≃ₜ ℂ) (ψ φ : ℂ → ℂ) (s₀ : ℝ) (G : ℕ → ℂ → ℂ) (k : ℕ) where
  stage : AtStage A x ψ φ s₀ G k (8*(m+1))
  center : ∀ i, A.chart i 0 = (quad x)^[i.val] 0
  disks : ℂ → Set ℂ
  charts : ℂ → ℂ → ℂ
  frames : DiskFrames (markSet m x P (8*(m+1))) disks charts
  layer : Layered m x P ψ φ s₀ G k (8*(m+1)) disks
  roof : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (disks b) (rawBad x (8*(m+1)))
  excluded : (roofExceptions roof).Finite
  label : ℂ → Fin (m+1)
  labels : ∀ a ∈ markSet m x P (8*(m+1)),
    (P ∘ quad x)^[8*(m+1)] a = (quad x)^[(label a).val] 0 ∧
    MapsTo (quad x)^[8*(m+1)] (disks a) (B.island (label a))
  radius : ℝ
  proj : ℂ → ℂ
  aux : AuxCover A B x (8*(m+1)) radius proj
  mass : ∀ h : ℕ, 0 < h → ∃ Y : ℂ → Finset (List C(I,ℂ)),
    Nonempty (∀ l : Lane A, SignedLane l.rep frames roof B label proj h
      (visitLimit (2^8) h) (codeLimit (2^8) h) Y) ∧
    ∀ i, (m+1 : ℕ) * (301/10000*B.width i - earlyCost h) ≤
      A.trimmedMass (roofExceptions roof) (earlyCode frames h (visitLimit (2^8) h) Y)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
