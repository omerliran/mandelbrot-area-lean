module

public import MandelbrotArea.RimReturnPlaneFlatCompare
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
# Velocity and rate control on the full orbit segment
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

/-- The same two constants work for all times, including those after
the second visit. The velocity estimate needs no derivative floor. -/
public theorem simultaneous (Ω : Source c k r ρ A B δ)
    (m : 1 ≤ M) (d₀ : 2*M ≤ R) (p : Polar.Bound c k M R)
    (t : 1 ≤ T) (q : Duo.Pair c k i j T σ (1/2))
    (d₁ : 0 < d) (v : d < σ) (w : d ≤ 1)
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (μ₀ : 0 < μ) (y : μ ≤ ‖Moment.charge c k j i‖)
    (f : R*(40*π*Real.sqrt (Moment.fraction c i j)) ≤ μ/2)
    (e : 0 < η) (u : (Moment.visits c k k (Moment.point c k i) d).card ≤ N)
    (a : ∀ n ∈ Moment.visits c k k (Moment.point c k i) d, η ≤ ‖dyn c (n+1)‖)
    (l : n ≤ k) (z : 1 ≤ K) (x : ‖Moment.point c k n‖ ≤ K) :
    let V := ‖velocity c i - velocity c j‖
    let C := N*(4096*A/η*(T+1)*M)
    let D := N*(price A (T+1) M η * A)
    velocity c i ≠ velocity c j ∧
      μ*‖velocity c n - velocity c k‖ ≤ 2*V*(R*(132*π*Real.log (40*A*K))+2*C) ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ ‖dyn c (n+1)‖ →
      μ*‖rate c n‖ ≤ 2*V*(R*max 1 (FlightCut.cap (FlightResponse.slice A (2*R)/K) θ)+D) := by
  have s := one_pos.trans_le Ω.norm
  have r₁ := one_pos.trans_le m
  have k₁ := one_pos.trans_le t
  have j₁ : 1 ≤ 2*R := by linarith only [d₀,m]
  have b := v.trans_le q.separate.1
  obtain ⟨F,U,Y⟩ := local_part Ω l t m q.left b w e u a
  obtain ⟨G,Z,X⟩ := local_part Ω le_rfl t m q.left b w e u a
  have E : ∀ z, TestedOn c k M z → ‖Duo.difference c k n k z - (F z-G z)‖ ≤
      2*(N*(4096*A/η*(T+1)*M)) := by
    intro z h
    rw [Duo.difference,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (Y _ h) (X _ h))
  obtain ⟨J,I⟩ := compare Ω m d₀ p q d₁ v w H μ₀ y f (relative Ω l j₁ z x)
    (G:=fun z ↦ F z-G z) (fun z h ↦ (U z h).sub (Z z h)) E (by positivity)
  refine ⟨J,I,?_⟩
  intro θ θ₀ θ₁
  obtain ⟨β,g⟩ := QuadTransfer.construct (Ω.returns.nonzero (n+1))
  obtain ⟨G,D,O⟩ := local_matrix Ω l g t m q.left b w e u a
  have P := price_pos Ω.norm (show 1 ≤ T+1 by linarith only [t]) m e
  exact (compare Ω m d₀ p q d₁ v w H μ₀ y f (logarithmic Ω l g j₁ z x θ₀ θ₁)
    D O (by positivity)).2

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
