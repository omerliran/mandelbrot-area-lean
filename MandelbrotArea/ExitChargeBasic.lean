module

public import MandelbrotArea.RunChargeMain
public import MandelbrotArea.WindowLengthCharge
public import MandelbrotArea.OmitBandMeasure
public import MandelbrotArea.SingleTestSum
public import MandelbrotArea.PathRejectOuter
public import MandelbrotArea.StripBarrierMain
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
# Testing selected exits in a single physical class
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

/-- This density works for every physical occurrence of one class. -/
@[expose] public def RunTest (S : Layout (Fin (m+1))) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (j : ℕ) (γ : C(I,ℂ)) (V : ℂ → ℝ) : Prop :=
  ∀ L J ξ, CappedRun S (P ∘ quad x)^[j] L J ξ →
    Same (markSet m x P j) γ ξ → Tested V L J

public theorem RunTest.increase (h : RunTest S x P j γ V₀)
    (q : V₀ ≤ W₀) : RunTest S x P j γ W₀ :=
  fun _ _ _ v w => (h _ _ _ v w).increase q

public theorem RunTest.same (h : RunTest S x P j γ V₀)
    (q : Same (markSet m x P j) γ ξ) : RunTest S x P j ξ V₀ :=
  fun _ _ _ v w => h _ _ _ v (q.trans w)

/-- A selected departure from a crossing center. Retain the physical
path, its projected family and the cost on its actual later lane. -/
public structure ExitPath (S : Layout (Fin (m+1))) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (j : ℕ) (X : Set C(I,ℂ)) (a b : ℂ) (γ : C(I,ℂ)) : Prop where
  left : γ 0 = a
  right : γ 1 = b
  projected : (projectPath x P)^[j] γ ∈ X
  lane : ∃ l : Lane S × Bool, Lane.carries l ((projectPath x P)^[j] γ) ∧
    RunCost S x P j γ (l.1.rep.span+2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
