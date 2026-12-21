module

public import MandelbrotArea.RimReturnPlaneOscillationJump
public import MandelbrotArea.SurgeryRootFloorBackward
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
# Excluding fixed positions of negligible weight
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

/-- Remove a fixed finite set of negligible orbit positions.
Closeness is measured in the original dynamical plane. -/
public theorem omit_finite (s : InfiniteReturns c)
    (H : ∀ x ∈ A₀, RootFloor.Light c x) (e : 0 < ε) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ ∀ {k : ℕ}, ‖critical k c‖ < d →
      ∀ I : Finset ℕ, (∀ n ∈ I, n ≤ k ∧ ∃ x ∈ A₀, dist (critical n c) x ≤ r) →
        (∑ n ∈ I, ‖dyn c n‖⁻¹) ≤ ε*weights c k := by
  induction A₀ using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro k _ I E
    have A : I = ∅ := Finset.eq_empty_of_forall_notMem fun n u ↦ by
      obtain ⟨_,x,h,_⟩ := E n u
      exact Finset.notMem_empty x h
    rw [A,Finset.sum_empty]
    exact (mul_pos e (weights_pos c k)).le
  | @insert x S _ ih =>
    obtain ⟨r,d,p,q,F⟩ := ih (fun y l ↦ H y (Finset.mem_insert_of_mem l)) (half_pos e)
    obtain ⟨R,m,J⟩ := H x (Finset.mem_insert_self ..) _ (half_pos e)
    obtain ⟨N,V⟩ := eventually_atTop.mp J
    obtain ⟨i,I,G⟩ := (Finset.range (N+1)).exists_min_image (fun n ↦ ‖critical n c‖)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    refine ⟨min R r,min d ‖critical i c‖,lt_min m p,
      lt_min q (norm_pos_iff.mpr (s.no_center i)),?_⟩
    intro k U B W
    obtain ⟨U₀,U₁⟩ := lt_min_iff.mp U
    have L : N ≤ k := le_of_not_gt fun l ↦
      U₁.not_ge (G k (Finset.mem_range.mpr (Nat.lt_succ_of_lt l)))
    rw [← Finset.sum_filter_add_sum_filter_not B (fun n ↦ dist (critical n c) x ≤ R)]
    have A := V k L (B.filter fun n ↦ dist (critical n c) x ≤ R) (by
      intro n h
      obtain ⟨Q,Y⟩ := Finset.mem_filter.mp h
      exact ⟨(W n Q).1,Y⟩)
    have C := F U₀ (B.filter fun n ↦ ¬dist (critical n c) x ≤ R) (by
      intro n h
      obtain ⟨Q,Y⟩ := Finset.mem_filter.mp h
      obtain ⟨D,z,Z,X⟩ := W n Q
      rcases Finset.mem_insert.mp Z with rfl|Z
      · exact (Y (X.trans (min_le_left ..))).elim
      exact ⟨D,z,Z,X.trans (min_le_right ..)⟩)
    exact (add_le_add A C).trans_eq (by ring)
end Oscillation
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
