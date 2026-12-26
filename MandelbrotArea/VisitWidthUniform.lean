module

public import MandelbrotArea.VisitWidthMain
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
# The same absolute width ceiling at every finer tolerance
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
  {μ : ℂ → ℝ} {𝒱 : Set (Set ℂ)}
  {V₀ W₀ : Set ℝ} {H₀ : ℝ} {K₁ : Lane A → Set ℝ}
  {ε : ℝ}

public theorem FitsStages.mono (v : FitsStages δ b₀ H₀ ε) (l : δ₀ ≤ δ) :
    FitsStages δ₀ b₀ H₀ ε := by
  intro m n k x ψ φ s G d
  apply v ⟨d.frame,d.slice,d.legs,d.pos,d.depth,?_⟩
  intro i p j a b z e
  obtain ⟨y,g,r⟩ := d.near i p j a b z e
  exact ⟨y,g,r.trans_le (mul_le_mul_of_nonneg_right l diam_nonneg)⟩

/-- A bound for every initial label of every centered finite marked
block at the specified accuracy. -/
@[expose] public def InitialCeiling (W δ : ℝ) (b₀ : Sizes) :=
  ∀ {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ},
    MarkedBlock δ b₀ m n x ψ φ s G k P → 2 ≤ m →
    ∀ B : Layout (Fin (m+1)), AtStage B x ψ φ s G k 0 →
    (∀ i, B.chart i 0 = (quad x)^[i.val] 0) → ∀ i, B.width i ≤ W

/-- Fix the ceiling before requesting any finer relative tolerance.
The accuracy can depend on the weak sizes, the ceiling cannot. -/
public theorem initial_ceiling :
    ∃ W : ℝ, 0 < W ∧ ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ b₀ : Sizes,
      ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ δ ≤ 1/2 ∧ FitsStages δ b₀ a ε ∧
        InitialCeiling W δ b₀ := by
  refine ⟨max 1 (visitCeiling visitBudget),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro ε p q b₀
  obtain ⟨a,r,_,u,_,v⟩ := fits_stages b₀ (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  obtain ⟨b,t,h,w,l,f⟩ := fits_stages b₀ p q
  refine ⟨b,min r t,h,lt_min u w,(min_le_right _ _).trans l,f.mono (min_le_right _ _),?_⟩
  intro m n k x ψ φ s G P d z B g c i
  exact (FitsStages.width_ceiling (v.mono (min_le_left r t)) d z g c i).trans (le_max_right _ _)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
