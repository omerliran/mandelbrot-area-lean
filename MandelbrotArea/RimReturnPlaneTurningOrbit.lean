module

public import MandelbrotArea.RimReturnPlaneTurningForce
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Cancellation at a nearby parameter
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

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Turning
open Revisit Pivot Still

/-- Even if the visit producing small slopes is at a different
depth, every moving bounded visit now has both kinds of zero.
The derivative zero is also an exact cancellation of reciprocals. -/
public theorem orbit (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (o : 0 < δ) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ {k i : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → Small c k η → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      Still.moves c k i α R ε →
      (∃ z ∈ ball c (δ*R), deriv (critical i) z = 0 ∧
        dyn z i ≠ 0 ∧ partialSum z (i+1) = 0) ∧
        ∃ w ∈ ball c (δ*R), dslope (critical i) c w = 0 := by
  obtain ⟨β,P,V⟩ := exists_between v
  have a := p.trans P
  obtain ⟨M,d,m,h,G⟩ := Still.outer s f b t u a V
  obtain ⟨τ,q,H⟩ := force m (div_pos p a) ((div_lt_one a).mpr P) (lt_min o one_pos) e
  obtain ⟨η,l,F,Z,J⟩ := slope_bound s f b t u q
  refine ⟨η,min d l,F,lt_min h Z,?_⟩
  rintro k i R U Y S I Q y D W ⟨x,X,A⟩
  have r := norm_pos_iff.mpr (s.no_center k)
  have K := mul_le_of_le_one_left y.le V.le
  have O : ∀ z ∈ closedBall c (β*R), ‖critical i z-critical i c‖ ≤ M*‖critical k c‖ := by
    intro z B
    exact G U (lt_min_iff.mp Y).1 I Q
      ((mem_closedBall.mp B).trans (mul_le_mul_of_nonneg_left D a.le))
      ((mul_le_mul_of_nonneg_left ((mem_closedBall.mp B).trans K) (weights_pos c i).le).trans W)
  have N := (mul_le_mul_of_nonneg_right K (norm_nonneg _)).trans
    (J U (lt_min_iff.mp Y).2 S I Q y D W)
  obtain ⟨⟨z,C,M₀⟩,w,E,H₀⟩ := H (a:=x) (mul_pos a y) r (critical_entire i) O N
    (by rw [← mul_assoc,div_mul_cancel₀ _ a.ne'];exact mem_closedBall.mp X) A
  have L₀ : ball c (min δ 1*(β*R)) ⊆ ball c (δ*R) :=
    ball_subset_ball (mul_le_mul (min_le_left ..) K (mul_pos a y).le o.le)
  have l₀ : z ∈ ball c (proximity c k) :=
    ball_subset_ball ((mul_le_of_le_one_left (mul_pos a y).le (min_le_right ..)).trans
      (K.trans D)) C
  have B₀ : dyn z i ≠ 0 := dyn_before_return fun j g ↦
    gap_clear c k z l₀ j (lt_trans g (Nat.lt_succ_of_le I))
  refine ⟨⟨z,L₀ C,M₀,B₀,?_⟩,w,L₀ E,H₀⟩
  rw [partialSum,← ratio_up_to B₀,M₀,zero_div]
end Turning
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
