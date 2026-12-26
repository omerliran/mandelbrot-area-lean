module

public import MandelbrotArea.FirstArrivalCut
public import MandelbrotArea.FirstArrivalEdge
public import MandelbrotArea.FirstArrivalLabels
public import MandelbrotArea.FirstArrivalEarlier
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
# A stopped code gives exact contacts up to the first arrival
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

public theorem FirstStop.arrive (h : FirstStop h₀ ω v)
    (u : PhysicalWord f p cL α a β b ω) (k : M.Finite) :
    ∃ r ∈ Ioc α β, Arrival f p cL α a r (stopMark v) v := by
  obtain ⟨⟨w,e⟩,_,l,γ,rfl,n⟩ := h
  rw [stopMark_append]
  exact u.arrival_cut k e.symm n

/-- A stopped code identifies the terminal label and all visited labels.
The arrival time is unique on each leaf. -/
public theorem earlyCode.arrival
    (r₀ : earlyCode d h₀ b₁ Z₁ L) (k : (markSet m x P h).Finite) :
    ∃ a ∈ labels m x, ∃ η ∈ Z₁ a, η.length < b₁ ∧
      (sourcesOf η).card = h₀ ∧ (reachedMarks η (stopMark η)).card = h₀+1 ∧
      ∃ cL : ContinuousOn L (Icc 0 1), ∃ r ∈ Ioc (0:ℝ) 1, ∃ v,
        MatchWord (markSet m x P h) v η ∧
        Arrival d (Subset.refl _) cL 0 a r (stopMark η) v ∧
        L r ∈ frontier (D (stopMark η)) ∧
        ∀ y, (∃ t ∈ Icc (0:ℝ) r, DiskHit (markSet m x P h) D L t y) ↔
          y ∈ reachedMarks η (stopMark η) := by
  obtain ⟨a,b,l,_,cL,ω,v,u,s,e,η,p,j⟩ := r₀
  obtain ⟨r,t,q⟩ := s.arrive u k
  obtain ⟨f,g,m⟩ := j.stop
  rw [f] at q
  have i : reachedMarks v (stopMark η) = reachedMarks η (stopMark η) := by
    rw [reachedMarks,reachedMarks,g]
  refine ⟨a,l.mark,η,p,m ▸ e,g ▸ s.2.1,?_,cL,r,t,v,j,q,q.edge,fun y => ?_⟩
  · rw [← i,q.card,s.2.1]
  · rw [← i]
    exact q.visited k

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
