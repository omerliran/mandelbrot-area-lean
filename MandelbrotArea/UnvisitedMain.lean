module

public import MandelbrotArea.UnvisitedSplit
public import MandelbrotArea.UnvisitedTrim
public import MandelbrotArea.UnvisitedBlock
public import MandelbrotArea.UnvisitedHit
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
# Whole-prefix homotopy away from all unvisited disks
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

/-- Equal lists of gap classes imply homotopy of the entire capped prefixes
relative to all disks omitted by the first word. -/
public theorem Arrival.same_caps
    (u : Arrival f p cL α a β b ω)
    (v : Arrival f p cL' α' a β' b ω')
    (k : M.Finite) (i : K ⊆ M)
    (s : Disjoint K (↑(reachedMarks ω b) : Set ℂ))
    (m : MatchWord M ω ω') :
    ∃ (d : CutPiece K M D L α β a b) (d' : CutPiece K M D L' α' β' a b),
      Same K (d.path cL f p i) (d'.path cL' f p i) := by
  have h := u.avoids_disks k i s
  have h' := v.avoids_disks k i ((m.reached b) ▸ s)
  obtain ⟨na,nb⟩ := h.ends u.word
  obtain ⟨γ,η,j,l,t⟩ := u.block i h m
  obtain ⟨_,_,a₀,b₀,d⟩ := u.word.trim_block k i j
  obtain ⟨_,_,a₁,b₁,d'⟩ := v.word.trim_block k i l
  obtain ⟨q,g⟩ := d.with_last b₀ k nb
  obtain ⟨q',g'⟩ := d'.with_last b₁ k nb
  have c := a₀.cut k i na
  have c' := a₁.cut k i na
  exact ⟨u.cut i h,v.cut i h',c.match_split q _ c' q' _ na
    ((a₀.contract k i na c).trans (a₁.contract k i na c').symm)
    (g.trans (t.trans g'.symm))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
