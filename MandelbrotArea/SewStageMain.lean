module

public import MandelbrotArea.SewStageProject
public import MandelbrotArea.SewStageReverse
public import MandelbrotArea.SewStageMatch
public import MandelbrotArea.SewStageWalk
public import MandelbrotArea.SewStageEdge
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
# Transferring significant gaps between complete matching words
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
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}

/-- In matching fine words, an essential coarse gap has a partner
on the other physical path with exactly the same ordered labels. -/
public theorem PhysicalWord.transfer_gap
    {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
    {α' β' : ℝ} {a' b' : ℂ}
    (v : PhysicalWord f p cL α a β b ω)
    (v' : PhysicalWord f p cL' α' a' β' b' ω')
    (i : K ⊆ M) (k : M.Finite) (m : MatchWord M ω ω')
    (g : DiskGap K D L α₁ β₁ y z) (l : α ≤ α₁) (r : β₁ ≤ β)
    (e : g.essential cL f (i.trans p)) :
    ∃ s t, α' ≤ s ∧ t ≤ β' ∧
      ∃ h : DiskGap K D L' s t y z,
        h.essential cL' f (i.trans p) ∧
        Same K (g.path cL f (i.trans p)) (h.path cL' f (i.trans p)) := by
  obtain ⟨u,w,q,b,h⟩ := v.interval_word k l g.lt.le r
    (g.left.promote i) (g.right.promote i)
  obtain ⟨γ,s,t⟩ := g.block i k h e
  rw [b] at m
  obtain ⟨u',w',q',b',d⟩ := m.middle
  obtain ⟨η,s',t'⟩ := s.transfer i d
  obtain ⟨r₁,r₂,l',r',a₁,b₁,h'⟩ := v'.word_interval b'
  obtain ⟨s₁,s₂,d₁,d₂,g'⟩ := h'.trim_block k i s'
  exact ⟨s₁,s₂,l'.trans d₁.le,d₂.le.trans r',g'.partner g i e (t.trans t')⟩

/-- The finite word on one interval uses exactly its essential gaps. -/
public theorem PhysicalWord.mem_iff (v : PhysicalWord f p cL α a β b ω) :
    γ ∈ ω ↔ ∃ s t, α ≤ s ∧ t ≤ β ∧ ∃ y z, ∃ g : DiskGap M D L s t y z,
      g.essential cL f p ∧ γ = g.path cL f p := by
  refine ⟨v.occurrence,?_⟩
  rintro ⟨s,t,l,r,y,z,g,h,rfl⟩
  exact v.includes g h l r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
