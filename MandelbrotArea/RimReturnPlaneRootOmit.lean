module

public import MandelbrotArea.RimReturnPlaneRootWide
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
# Schottky control from reflected critical values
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- A common omission condition for pullbacks containing c.
The reflected values are omitted by injectivity at the next step. -/
@[expose] public def Reflects (c : ℂ) (n : ℕ) (U : Set ℂ) :=
  ∀ z ∈ U, ∀ i < n, (quad c)^[i] z ≠ 0 ∧ (quad c)^[i] z ≠ -critical i c

public lemma collapse (s : c ∉ attracting) (J : Rescaling.Branch c n j B d)
    (p : 0 < δ) (l : δ ≤ 1) (a : 0 < r) (m : r < t)
    (H : Punctures.Core 0 t r (t-r) L) (v : 8*(Punctures.cost L 1+1) ≤ B*δ)
    (A : AnalyticOnNhd ℂ f (ball 0 t)) (M : f 0 = c)
    (W : Reflects c n (f '' ball 0 t)) :
    MapsTo f (closedBall 0 r) (ball c (δ*d)) := by
  let T : ℂ → ℂ := fun z ↦ (quad c)^[j] (f z) / (-critical j c)
  have b := neg_ne_zero.mpr (LocalSize.no_zero s j)
  have u : Punctures.Omits T 0 t := by
    refine ⟨fun z e ↦ (((iterate_entire c j) _ (mem_univ _)).comp (A z e)).div_const,
      fun z e ↦ div_ne_zero (W _ ⟨z,e,rfl⟩ _ J.short).1 b,fun z e g ↦ ?_⟩
    exact (W _ ⟨z,e,rfl⟩ _ J.short).2 ((div_eq_one_iff_eq b).mp g)
  have Q : ‖T 0‖ ≤ 1 := by
    unfold T
    rw [M,← critical_eq,norm_div,norm_neg,div_self (norm_ne_zero_iff.mpr (LocalSize.no_zero s j))]
  have C : ContinuousOn (fun z ↦ dist (f z) c) (closedBall 0 r) :=
    fun x h ↦ (A x (closedBall_subset_ball m h)).continuousAt.continuousWithinAt.dist tendsto_const_nhds
  intro z e
  by_contra X
  have g := le_of_not_gt (mt mem_ball.mpr X)
  have Y := mem_closedBall_self (x:=(0:ℂ)) a.le
  obtain ⟨y,U,E⟩ := (convex_closedBall (0:ℂ) r).isPreconnected.intermediate_value Y e C
    (show δ*d ∈ Icc (dist (f 0) c) (dist (f z) c) by
      rw [M,dist_self]
      exact ⟨(mul_pos p J.positive).le,g⟩)
  have Z := H.apply Y U u le_rfl Q
  unfold T at Z
  rw [norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s j))] at Z
  exact Z.not_gt (cross_cost J p l (Punctures.cost_one le_rfl _) v E)
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
