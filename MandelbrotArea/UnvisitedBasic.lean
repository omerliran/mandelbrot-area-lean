module

public import MandelbrotArea.SquareHullMain
public import MandelbrotArea.SewTrimMain
public import MandelbrotArea.SewBlockTransfer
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
# Capped prefixes relative to all unvisited disks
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
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}
  {ι : Type} {V₀ W₀ : ℂ → ℝ} {c₀ : ℕ} {U₀ : Set ℂ}
  {T₀ : ℂ → ℂ} {a₁ : ℂ} {l₀ : Lane S × Bool}
  {x₁ x₂ : ℂ} {p₀ : markSet m x P j ⊆ markSet m x P h}
  {Z : Finset (List C(I,ℂ))} {V₁ : Finset ℂ} {F' : Set (ℝ → ℂ)}
  {Idx : Type} {T₁ : Layout Idx}
  {P₁ P₂ : (ℝ → ℂ) → Prop} {U₁ : Finset ℂ}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}
  {δ₀ : ℝ} {F₀ : Set (ℝ → ℂ)}
  {h₀ : ℕ} {s₀ : ℝ}
  {b₁ : ℕ}
  {v w' w'' : List C(I,ℂ)}

  {s₁' s₂' : ℝ}

/-- Keep all unvisited disks simultaneously. -/
@[expose] public def AvoidDisks (K : Set ℂ) (D : ℂ → Set ℂ)
    (L : ℝ → ℂ) (α β : ℝ) : Prop :=
  ∀ s ∈ Icc α β, ∀ y ∈ K, L s ∉ D y

public theorem Arrival.avoids_disks (u : Arrival f p cL α a β b ω)
    (k : M.Finite) (e : K ⊆ M) (h : Disjoint K (↑(reachedMarks ω b) : Set ℂ)) :
    AvoidDisks K D L α β := by
  intro s t y j g
  have m := u.word.ends
  exact disjoint_left.mp h j ((u.visited k).mp
    ⟨s,t,⟨m.1.ordered m.2.1 t,e j,g⟩⟩)

public theorem Arrival.cut (u : Arrival f p cL α a β b ω)
    (e : K ⊆ M) (s : AvoidDisks K D L α β) :
    CutPiece K M D L α β a b := by
  refine ⟨u.word.ends.1,u.word.ends.2.1,u.lt.le,?_⟩
  intro r t h
  exact s r t _ h (interior_subset (f.layer.pointed _ (p (e h))).interior)

public theorem Arrival.nonempty (u : Arrival f p cL α a β b ω) : ω ≠ [] := by
  rintro rfl
  exact u.distinct (PhysicalWord.nil_iff.mp u.word).1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
