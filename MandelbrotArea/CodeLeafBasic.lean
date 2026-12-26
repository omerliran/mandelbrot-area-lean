module

public import MandelbrotArea.ExitChargeMain
public import MandelbrotArea.LaneWordsMatch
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
# Complete matching leaves and codes tested at cost eight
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

/-- A complete physical word matched to a code. The code itself
need not be realized by a physical leaf. -/
@[expose] public def CodeLeaf (d : DiskFrames (markSet m x P h) D χ)
    (a b : ℂ) (ω : List C(I,ℂ)) (L : ℝ → ℂ) : Prop :=
  ∃ cL : ContinuousOn L (Icc 0 1), ∃ w,
    PhysicalWord d (Subset.refl _) cL 0 a 1 b w ∧
    MatchWord (markSet m x P h) w ω

/-- A shared density of cost eight testing all leaves matching this
code and initial mark, with no restriction on their final mark. -/
@[expose] public def CheapCode (d : DiskFrames (markSet m x P h) D χ)
    (a : ℂ) (ω : List C(I,ℂ)) : Prop :=
  ∃ V, StripCost V 8 ∧ ∀ L b, CodeLeaf d a b ω L → TestCount V L 1

public theorem CodeLeaf.terminal (u : CodeLeaf d a b ω L)
    (v : CodeLeaf d a b' ω L') : b = b' := by
  obtain ⟨_,_,r,s⟩ := u
  obtain ⟨_,_,t,w⟩ := v
  exact r.terminal t (s.compare w)

public theorem CodeLeaf.continuous (u : CodeLeaf d a b ω L) :
    ContinuousOn L (Icc 0 1) := u.choose

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
