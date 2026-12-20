module

public import MandelbrotArea.RimReturnPlaneSeparatorRadii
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
# The disjoint coordinate family of bounded inverse branches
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

/-- All inverse branches with a fixed derivative cap at the base. -/
@[expose] public def branches (c : ℂ) (R C : ℝ) (m : ℕ) : Set (ℂ → ℂ) :=
  {Y | Pull c R (m+1) Y ∧ ‖mulAt c (Y c) (m+1)‖ ≤ C}

@[expose] public def poles (c : ℂ) (m : ℕ) (C : ℝ) : Set ℂ :=
  {z | (quad c)^[m+1] z = 0 ∧ ‖mulAt c z (m+1)‖ ≤ C}

/-- Uniform bounds and disjointness of the reciprocal coordinates
on the intermediate disk. -/
public theorem branch_frame (v : 0 < R) (u : Schottky.clear c R (n+1))
    (i₀ : i ≤ n) (m₀ : m ≤ n) (j₀ : j ≤ n)
    (F : Pull c R (j+1) Z) (M : Z a = critical i a)
    (g : a ∈ ball c r) (r₀ : r ≤ R) (t₀ : 0 < t) (t₁ : t < r)
    (h : Punctures.Core c r t D H) (b : 1 ≤ A)
    (s : ∀ z, (quad c)^[m+1] z = 0 → ‖critical i c‖ ≤ A*dist (critical i c) z)
    (X : ∀ Y ∈ branches c R C m, ∀ z ∈ ball c r, critical i z ≠ Y z) :
    ∀ Y ∈ branches c R C m, AnalyticOnNhd ℂ Y (ball c t) ∧
      ∀ z ∈ ball c t, critical i z ≠ Y z ∧ Z z ≠ Y z ∧
        ‖critical i z/(critical i z-Y z)‖ ≤ Punctures.cost H A := by
  have G := ball_subset_ball (x:=c) t₁.le
  have J := ball_subset_ball (x:=c) r₀
  intro Y y
  refine ⟨y.1.ana.mono (G.trans J),?_⟩
  intro z l
  refine ⟨X Y y _ (G l),?_,obstacle u i₀ m₀ (t₀.trans t₁) r₀ h b y.1
    (s _ (y.1.ends _ (mem_ball_self v))) (X Y y) l⟩
  intro e
  have E := (Punctures.agreement u (J (G l)) (Nat.succ_le_succ j₀)
    (Nat.succ_le_succ m₀) F y.1 e).2
  exact X _ y _ g (M.symm.trans (E (J g)))

public lemma branch_apart (u : Schottky.clear c R (n+1)) (m₀ : m ≤ n) (b : t ≤ R) :
    ∀ Y ∈ branches c R C m, ∀ W ∈ branches c R C m,
      EqOn Y W (ball c t) ∨ ∀ z ∈ ball c t, Y z ≠ W z := by
  intro Y i W j
  by_cases e : ∀ z ∈ ball c t, Y z ≠ W z
  · exact Or.inr e
  push Not at e
  obtain ⟨z,l,E⟩ := e
  have s := ball_subset_ball (x:=c) b
  exact Or.inl ((i.1.unique j.1 u (Nat.succ_le_succ m₀) (s l) E).mono s)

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
