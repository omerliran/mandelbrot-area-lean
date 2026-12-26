module

public import MandelbrotArea.RailLiftLane
public import MandelbrotArea.FirstArrivalUnique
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
# Signed records for first arrivals at a fresh physical disk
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

/-- The sign alphabet depends on the representative of the physical
word. No sign is imposed on a puncture outside its visited disks. -/
@[expose] public def stopTests (Z : Set ℂ) (D : ℂ → Set ℂ) (ξ : List C(I,ℂ)) :=
  railTests Z D (reachedMarks ξ (stopMark ξ))

@[expose] public def signedRecords (M Z : Set ℂ) (D : ℂ → Set ℂ) (h b₁ : ℕ)
    (T : Finset (List C(I,ℂ))) :=
  {c₀ : List C(I,ℂ) × Set ℂ | c₀.1 ∈ T ∧ c₀.1.length < b₁ ∧
    (reachedMarks c₀.1 (stopMark c₀.1)).card = h+1 ∧
    (↑(reachedMarks c₀.1 (stopMark c₀.1)) : Set ℂ) ⊆ M ∧
    c₀.2 ⊆ stopTests Z D c₀.1}

/-- A witness for this record on the vertical at s, stopping at β. -/
@[expose] public def usesRecord (E : Passage S) (f : DiskFrames M D χ)
    (F : ∀ b ∈ M, DiskRoof (D b) Z) (C : ℂ → ℂ → ℂ)
    (a : ℂ) (c₀ : List C(I,ℂ) × Set ℂ) (s β : ℝ) : Prop :=
  ∃ h : s ∈ E.trimmed (roofExceptions F), ∃ ω, ∃ u :
    Arrival f (Subset.refl _) (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β (stopMark c₀.1) ω,
    MatchWord M ω c₀.1 ∧ railSigns (stopTests Z D c₀.1) C
      (F (stopMark c₀.1) u.word.ends.2.1.mark).choice u.path = c₀.2

public theorem usesRecord.unique_time (u : usesRecord E f F C a c₀ s β)
    (v : usesRecord E f F C a c₀ s β') : β = β' := by
  obtain ⟨_,_,m,_⟩ := u
  obtain ⟨_,_,t,_⟩ := v
  exact m.unique_time t

public theorem usesRecord.time (u : usesRecord E f F C a c₀ s β) : β ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨_,_,m,_⟩ := u
  exact ⟨m.lt,m.word.ends.2.1.time.2⟩

public theorem usesRecord.mark (u : usesRecord E f F C a c₀ s β) : stopMark c₀.1 ∈ M := by
  obtain ⟨_,_,m,_⟩ := u
  exact m.word.ends.2.1.mark

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
