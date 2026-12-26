module

public import MandelbrotArea.CodeLeafMain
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
# Occupied codes for a single ordered primary pair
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

/-- At one ordered primary pair keep only complete words outside
the inexpensive codes. The ambient set F can be arbitrary. -/
@[expose] public def costlyLeaves (d : DiskFrames (markSet m x P h) D χ)
    (F : Set (ℝ → ℂ)) (a b : ℂ) (Z : Finset (List C(I,ℂ))) : Set (ℝ → ℂ) :=
  {L ∈ F | ∃ ω ∈ Z, ¬ CheapCode d a ω ∧ CodeLeaf d a b ω L}

/-- Only codes with an actual representative at this pair are used. -/
@[expose] public def usedCodes (d : DiskFrames (markSet m x P h) D χ)
    (F : Set (ℝ → ℂ)) (a b : ℂ) (Z : Finset (List C(I,ℂ))) :=
  Z.filter (fun ω => ¬ CheapCode d a ω ∧ ∃ L ∈ F, CodeLeaf d a b ω L)

public theorem usedCodes.select (w : ω ∈ usedCodes d F a b Z) :
    ¬ CheapCode d a ω ∧ ∃ L ∈ F, CodeLeaf d a b ω L :=
  (Finset.mem_filter.mp w).2

public theorem costlyLeaves.used (v : L ∈ costlyLeaves d F a b Z) :
    ∃ ω ∈ usedCodes d F a b Z, CodeLeaf d a b ω L := by
  obtain ⟨u,ω,h,t,r⟩ := v
  exact ⟨ω,Finset.mem_filter.mpr ⟨h,t,L,u,r⟩,r⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
