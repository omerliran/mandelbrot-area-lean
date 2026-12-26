module

public import MandelbrotArea.SewBlockClear
public import MandelbrotArea.SewBlockTransfer
public import MandelbrotArea.SewBlockProject
public import MandelbrotArea.SewBlockCut
public import MandelbrotArea.SewBlockList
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
# Contiguous blocks of matching physical words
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

/-- Cutting at two contact times exhibits a contiguous block. -/
public theorem PhysicalWord.interval_word (v : PhysicalWord f p cL α a β b ω)
    (k : M.Finite) (l : α ≤ s₁) (m : s₁ ≤ s₂) (r : s₂ ≤ β)
    (h : DiskHit M D L s₁ y) (t : DiskHit M D L s₂ z) :
    ∃ u w q, ω = u ++ (w ++ q) ∧ PhysicalWord f p cL s₁ y s₂ z w := by
  obtain ⟨u,v',a',_,b'⟩ := v.cut k ⟨l,m.trans r⟩ h
  obtain ⟨w,q,e,g,-⟩ := b'.cut k ⟨m,r⟩ t
  exact ⟨u,w,q,by rw [a',e],g⟩

/-- A contiguous block of the recorded paths is itself realized on
an original time interval, allowing its end connectors to be cut short. -/
public theorem PhysicalWord.word_interval {u w q : List C(I,ℂ)}
    (v : PhysicalWord f p cL α a β b ω) (t : ω = u ++ (w ++ q)) :
    ∃ s t, α ≤ s ∧ t ≤ β ∧ ∃ y z, PhysicalWord f p cL s y t z w := by
  obtain ⟨s,y,l,h⟩ := v.cut_list t
  obtain ⟨t,z,g,r⟩ := h.cut_list (l := w) (r := q) rfl
  exact ⟨s,t,l.ends.2.2,r.ends.2.2,y,z,g⟩

public theorem MatchWord.middle {u w q : List C(I,ℂ)}
    (v : MatchWord M (u ++ (w ++ q)) ω') :
    ∃ u' w' q', ω' = u' ++ (w' ++ q') ∧ MatchWord M w w' := by
  obtain ⟨u',v',h,_,t⟩ := v.split_left
  obtain ⟨w',q',e,g,-⟩ := t.split_left
  exact ⟨u',w',q',by rw [h,e],g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
