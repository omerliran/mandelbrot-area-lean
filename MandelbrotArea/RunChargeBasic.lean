module

public import MandelbrotArea.PathHistoryMain
public import MandelbrotArea.ByEndsMain
public import MandelbrotArea.LaneRecordCost
public import MandelbrotArea.OmitRunMain
public import MandelbrotArea.StageMassBasic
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
# Area charges for a fixed class of physical gaps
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

/-- One density, paid for once, for all actual intervals in the
specified physical class. The inverse marks are retained. -/
@[expose] public def RunCost (S : Layout (Fin (m+1))) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (j : ℕ) (γ : C(I,ℂ)) (θ : ℝ) : Prop :=
  ∃ V, StripCost V θ ∧
    ∀ L J ξ, CappedRun S (P ∘ quad x)^[j] L J ξ →
      Same (markSet m x P j) γ ξ → Tested V L J

public theorem RunCost.mono (h : RunCost S x P j γ θ) (e : θ ≤ ε) :
    RunCost S x P j γ ε := by
  obtain ⟨V,u,t⟩ := h
  exact ⟨V,u.mono e,t⟩

public theorem RunCost.same (h : RunCost S x P j γ θ)
    (e : Same (markSet m x P j) γ ξ) :
    RunCost S x P j ξ θ := by
  obtain ⟨V,u,t⟩ := h
  exact ⟨V,u,fun _ _ _ r b => t _ _ _ r (e.trans b)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
