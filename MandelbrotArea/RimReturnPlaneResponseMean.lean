module

public import MandelbrotArea.RimReturnPlaneResponseApprox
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
# Mean and uniform solvability of the parameter recurrence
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

/-- The bound on the response is independent of the horizon.
The response itself is allowed to depend on the horizon. -/
@[expose] public def Mean (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ∃ Y : ℕ → ℂ,
    (∀ i ≤ n, ‖Y i‖ ≤ M) ∧ defect c Y n ≤ ε*weights c n

/-- This stronger version is a uniform approximate solution of the
recurrence with no prescribed initial value. -/
@[expose] public def Approximate (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∃ Y : ℕ → ℂ,
    (∀ i, ‖Y i‖ ≤ M) ∧ ∀ i, miss c Y i ≤ ε

public lemma linear (c : ℂ) (n : ℕ) :
    miss c (fun i ↦ deriv (critical i) c) n = 0 := by
  simp only [miss,(Turning.recurrence c n).2,sub_self,norm_zero]

public lemma exact_zero (c : ℂ) (n : ℕ) :
    defect c (fun i ↦ deriv (critical i) c) n = 0 := by
  induction n with
  | zero =>
    rw [defect,show critical 0 = id from rfl,deriv_id,sub_self,norm_zero]
  | succ n ih => rw [defect,ih,linear,zero_mul,zero_add]

public theorem mean_of_eventually
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∃ Y : ℕ → ℂ,
      (∀ i ≤ n, ‖Y i‖ ≤ M) ∧ defect c Y n ≤ ε*weights c n) : Mean c := by
  intro ε e
  obtain ⟨M,m,H⟩ := h ε e
  obtain ⟨N,J⟩ := eventually_atTop.mp H
  obtain ⟨j,_,Q⟩ := (Finset.range (N+1)).exists_max_image
    (fun i ↦ ‖deriv (critical i) c‖) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max M ‖deriv (critical j) c‖,m.trans (le_max_left ..),?_⟩
  intro n
  rcases le_or_gt N n with I|I
  · obtain ⟨Y,A,R⟩ := J n I
    exact ⟨Y,fun i T ↦ (A i T).trans (le_max_left ..),R⟩
  refine ⟨fun i ↦ deriv (critical i) c,fun i T ↦ ?_,?_⟩
  · exact (Q i (Finset.mem_range.mpr (by omega))).trans (le_max_right ..)
  rw [exact_zero]
  exact (mul_pos e (weights_pos c n)).le

public lemma uniform_defect (h : ∀ i, miss c Y₀ i ≤ ε) (e : 0 < ε) (n : ℕ) :
    defect c Y₀ n ≤ ‖1-Y₀ 0‖ + ε*weights c n := by
  induction n with
  | zero => rw [defect];exact le_add_of_nonneg_right (mul_pos e (weights_pos ..)).le
  | succ n ih =>
    rw [defect,weights_step,mul_add,← add_assoc]
    exact add_le_add ih (mul_le_mul_of_nonneg_right (h _) (by positivity))

public theorem of_approximate (s : InfiniteReturns c) (h : Approximate c) : Mean c := by
  apply mean_of_eventually
  intro ε e
  obtain ⟨M,m,Y,D,Q⟩ := h _ (half_pos e)
  refine ⟨M,m,?_⟩
  filter_upwards [(RootFloor.divergent s).eventually
    (eventually_ge_atTop (‖1-Y 0‖/(ε/2)))] with n N
  refine ⟨Y,fun i _ ↦ D i,?_⟩
  linarith only [uniform_defect Q (half_pos e) n,(div_le_iff₀ (half_pos e)).mp N]

public theorem interior (a : c ∈ _root_.interior MandelbrotArea.M) : Approximate c := by
  obtain ⟨C,_,H⟩ := RootFloor.in_M_bound a
  intro ε e
  refine ⟨max 1 C,le_max_left ..,fun i ↦ deriv (critical i) c,
    fun i ↦ (H i).trans (le_max_right ..),fun i ↦ ?_⟩
  rw [linear]
  exact e.le
end Response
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
