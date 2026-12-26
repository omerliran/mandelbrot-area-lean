module

public import MandelbrotArea.RootStepMain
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
# Transitions at omitted marks are fixed by the stopped code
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

/-- For any omitted mark the two physical prefixes give exactly the
same transition between chosen roots on their start and end disks. -/
public theorem Arrival.step_iff
    (u : Arrival f p cL α a β b ω)
    (v : Arrival f p cL' α' a β' b ω')
    (k : M.Finite) (s : z ∈ M) (n : z ∉ reachedMarks ω b)
    (m : MatchWord M ω ω')
    (l : BranchOn z (D a) C) (r : BranchOn z (D b) R) :
    RootStep z (leafArc cL u.word.ends.1.time.1 u.lt.le u.word.ends.2.1.time.2)
        (C (L α)) (R (L β)) ↔
      RootStep z (leafArc cL' v.word.ends.1.time.1 v.lt.le v.word.ends.2.1.time.2)
        (C (L' α')) (R (L' β')) := by
  have i : {z} ⊆ M := singleton_subset_iff.mpr s
  obtain ⟨t,t',y⟩ := u.same_caps v k i (disjoint_singleton_left.mpr n) m
  obtain ⟨na,nb⟩ := (u.avoids_disks k i (disjoint_singleton_left.mpr n)).ends u.word
  have off (x : ℂ) (g : x ∈ M) (w : x ∉ ({z} : Set ℂ)) : z ∉ D x := by
    intro q
    have b : z ∈ D x ∩ N := ⟨q,p s⟩
    rw [f.layer.isolated (p g)] at b
    exact w (mem_singleton_iff.mp b).symm
  have a₀ := off a u.word.ends.1.mark na
  have b₀ := off b u.word.ends.2.1.mark nb
  have b := RootStep.capped (t.caps cL f p i) l r a₀ b₀
  have d := RootStep.capped (t'.caps cL' f p i) l r a₀ b₀
  simp only [CutPiece.arc,leafArc,ContinuousMap.coe_mk,leafTime_zero,leafTime_one] at b d
  exact b.trans (Iff.trans ⟨fun o => o.transfer y rfl,fun o => o.transfer y.symm rfl⟩ d.symm)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
