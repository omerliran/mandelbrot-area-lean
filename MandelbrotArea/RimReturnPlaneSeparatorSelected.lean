module

public import MandelbrotArea.RimReturnPlaneSeparatorQuiet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An alternative between an interior visit and failure of coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

public lemma loosen {b₁ b₂ : ℕ}
    (h : Sweep.NearlyNeutral.Match c k b₁ L κ₁ 1 δ i y₀)
    (l : b₂ ≤ b₁) (e : δ ≤ ε) : Sweep.NearlyNeutral.Match c k b₂ L κ₁ 1 ε i y₀ := by
  obtain ⟨a,b,u,g,r,j⟩ := h
  exact ⟨a,b,(Nat.mul_le_mul_right _ l).trans u,
    ⟨g.pos,g.returns,g.repels,g.close.trans_le (by linarith only [e])⟩,
    r.trans_le (mul_le_mul_of_nonneg_right e (sq_nonneg _)),
    fun m H ↦ (j m H).trans_le e⟩

/-- At a late visit this hypothesis uses failure of coverage.
The case with room for a fixed fraction of the elapsed time is unconditional. -/
@[expose] public def Available (c : ℂ) (A k i : ℕ) :=
  ¬Ample c ∨ i+1 ≤ A*(k-i)

public lemma Matching.available (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
    {A : ℕ} (a : 0 < A) (W : ∀ᶠ v in l, Available c A (κ₀ v) (I₀ v)) :
    ¬Ample c ∨ ∀ n : ℕ, ∀ᶠ v in l, I₀ v + n*(y₁ v).1 ≤ κ₀ v := by
  by_cases h : Ample c
  · right
    intro n
    filter_upwards [W,hw.base,hw.early (A*n)] with v V E G
    have q := G.trans (V.resolve_left (not_not.mpr h))
    rw [Nat.mul_assoc] at q
    have R := Nat.le_of_mul_le_mul_left q a
    have K := E.2.2.1
    omega
  exact .inl h

public structure Selected (c : ℂ) (k i A m : ℕ) (y : ℕ × ℂ)
    (B T α κ₁ : ℝ) : Prop where
  shield : Shielded c k B
  base : Base c k (α*‖critical k c‖)
  time : i ≤ k
  size : ‖critical i c‖ ≤ T*‖critical k c‖
  mark : Sweep.NearlyNeutral.Marked c k (α*‖critical k c‖) ((T/α)^2) κ₁ m y
  place : Available c A k i

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
