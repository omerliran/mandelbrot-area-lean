module

public import MandelbrotArea.SewContactMain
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
# Nonempty blocks spliced through specified marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}

/-- A nonempty list spliced from the right. Only the intermediate
vertices are required to be in the specified set. -/
public inductive SewBlock (W : Set ℂ) : List C(I,ℂ) → C(I,ℂ) → Prop where
  | single (γ : C(I,ℂ)) : SewBlock W [γ] γ
  | cons {γ η : C(I,ℂ)} {ω : List C(I,ℂ)}
      (tail : SewBlock W ω η) (q : γ 1 = η 0) (j : γ 1 ∈ W) :
      SewBlock W (γ :: ω) (splice γ η q)

public theorem SewBlock.cases_cons (h : SewBlock W (ξ :: ω) γ) :
    (ω = [] ∧ γ = ξ) ∨
      ∃ η, SewBlock W ω η ∧ ξ 1 ∈ W ∧ ∃ q : ξ 1 = η 0, γ = splice ξ η q := by
  cases h with
  | single => exact .inl ⟨rfl,rfl⟩
  | cons v q j => exact .inr ⟨_,v,j,q,rfl⟩

public theorem PhysicalWord.nil_iff :
    PhysicalWord f p cL α a β b [] ↔ a = b ∧ Connector f p cL α β a := by
  constructor
  · intro h
    cases h with
    | nil v => exact ⟨rfl,v⟩
  rintro ⟨rfl,v⟩
  exact .nil v

public theorem PhysicalWord.pos_duration (v : PhysicalWord f p cL α a β b ω)
    (e : ω ≠ []) : α < β := by
  cases v with
  | nil _ => exact (e rfl).elim
  | cons u g _ v => exact u.le.trans_lt (g.lt.trans_le v.ends.2.2)

public theorem PhysicalWord.occurrence
    (v : PhysicalWord f p cL α a β b ω) (h : ξ ∈ ω) :
    ∃ s t, α ≤ s ∧ t ≤ β ∧ ∃ y z, ∃ g : DiskGap M D L s t y z,
      g.essential cL f p ∧ ξ = g.path cL f p := by
  induction v with
  | nil => cases h
  | cons u g e rest ih =>
    rcases List.mem_cons.mp h with head | tail
    · exact ⟨_,_,u.le,rest.ends.2.2,_,_,g,e,head⟩
    obtain ⟨s,t,l,r,w⟩ := ih tail
    exact ⟨s,t,u.le.trans (g.lt.le.trans l),r,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
