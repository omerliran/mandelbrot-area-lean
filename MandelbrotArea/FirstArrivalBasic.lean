module

public import MandelbrotArea.BoxStopFloor
public import MandelbrotArea.SewBlockList
public import MandelbrotArea.DiskWordVisit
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
# The stopping disk is reached for the first time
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

/-- The prefix ends precisely on first contact with a new terminal disk.
Its word gives all earlier visits, including isolated contacts. -/
public structure Arrival (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) (α : ℝ) (a : ℂ) (β : ℝ) (b : ℂ)
    (ω : List C(I,ℂ)) : Prop where
  word : PhysicalWord f p cL α a β b ω
  lt : α < β
  fresh : b ∉ sourcesOf ω
  before : ∀ t ∈ Ico α β, ∀ y, DiskHit M D L t y → y ∈ sourcesOf ω

public theorem Arrival.miss (h : Arrival f p cL α a β b ω)
    (q : τ ∈ Ico α β) : L τ ∉ D b := by
  intro e
  have r := h.word.ends
  exact h.fresh (h.before τ q b
    ⟨⟨r.1.time.1.trans q.1,q.2.le.trans r.2.1.time.2⟩,r.2.1.mark,e⟩)

public theorem Arrival.start (h : Arrival f p cL α a β b ω) : a ∈ sourcesOf ω :=
  h.before α ⟨le_rfl,h.lt⟩ a h.word.ends.1

public theorem Arrival.distinct (h : Arrival f p cL α a β b ω) : a ≠ b := by
  rintro rfl
  exact h.fresh h.start

/-- The full finite set of disk labels for a word with its final arrival. -/
@[expose] public def reachedMarks (ω : List C(I,ℂ)) (b : ℂ) : Finset ℂ :=
  insert b (sourcesOf ω)

public theorem Arrival.visited (h : Arrival f p cL α a β b ω) (k : M.Finite) :
    (∃ s ∈ Icc α β, DiskHit M D L s y) ↔ y ∈ reachedMarks ω b := by
  rw [h.word.visits k,reachedMarks,Finset.mem_insert,or_comm]

/-- Final arrival of a nonempty coded prefix. -/
@[expose] public def stopMark (ω : List C(I,ℂ)) : ℂ :=
  ((ω.map (fun γ => γ 1)).getLast?).getD 0

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
