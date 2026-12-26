module

public import MandelbrotArea.SignedStopMain
public import MandelbrotArea.BoxStopFloor
public import MandelbrotArea.StripEndCut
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
# Shared projection data and transverse mass on retained lanes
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

/-- One radius and one projection simultaneously for every physical
box and every low band needed in the target. -/
public structure AuxCover (A B : Layout Idx) (x : ℂ) (n : ℕ) (R : ℝ) (H : ℂ → ℂ) : Prop where
  pos : 0 < R
  post : rawPost x n ⊆ ball 0 R
  proj : Projection (punctured (rawPost x n) R) H
  boxes : ∀ l : Lane A,
    MapsTo (quad x)^[n] (l.rep.start.chart '' l.rep.box) (ball 0 R)
  pools : ∀ i, B.pool i (2/5) ⊆ ball 0 R

public theorem AuxCover.islands {A B : Layout Idx} (u : AuxCover A B x n R H) (i : Idx) :
    B.island i ⊆ ball 0 R := fun _ h => u.pools i (.inl h)

/-- Full transverse cost on the retained open set, with arbitrary
membership tests allowed. -/
@[expose] public def Layout.trimmedMass (S : Layout Idx) [Fintype (Lane S)]
    (T : Set ℂ) (p : (ℝ → ℂ) → Prop) :=
  ∑ l : Lane S, volume.real {s ∈ l.rep.trimmed T | p (l.rep.leaf s)}

@[expose] public def signedLimit (h : ℕ) := codeLimit (2^8) h * 2 ^ (2048 * (h+1))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
