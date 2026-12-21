module

public import MandelbrotArea.RimReturnPlaneStillShield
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
# Outer bounds at all compact fractions of a center disk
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
namespace Still
open Revisit Pivot

/-- Ratios of a bounded return to any nonzero orbit position, on
an arbitrary prescribed fraction of the nearest-center disk. -/
public theorem fractions (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < α) (v : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k i j : ℕ} {a : ℂ}, Shielded c k B → i ≤ k → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ → dist a c ≤ α*proximity c k →
      ‖critical j a/critical i a‖ ≤ C := by
  let H := 2/(1-α)
  have A := sub_pos.mpr v
  have h : 1 ≤ H := by unfold H; rw [le_div_iff₀ A];linarith only [p]
  refine ⟨max 1 (ratioBound H (T^2*B)*Rescaling.Span.thickness H+1),le_max_left ..,?_⟩
  intro k i j a U I J M D
  have q := proximity_pos s.exceptional_mem.2 k
  let d := (1-α)*proximity c k/2
  have r : 0 < d := by unfold d; positivity
  have V : ‖Moment.point c k j‖ ≤ T := by
    rwa [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))]
  refine le_trans ?_ (le_max_right ..)
  apply ratio_bound (r:=α*proximity c k+d) s b t U I J V q (gap_clear c k) r ?_ h ?_ ?_
  · unfold d
    linarith only
  · rw [show H*d = proximity c k by unfold H d;field_simp]
    unfold d
    linarith only [mul_pos A q]
  · exact add_le_add_left D _

/-- A priori boundedness at *each* bounded return, using its own
cumulative mass for the scale. -/
public theorem outer (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ {k i : ℕ} {a : ℂ},
      Shielded c k B → ‖critical k c‖ < d → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist a c ≤ α*proximity c k → weights c i*dist a c ≤ L*‖critical k c‖^2 →
      ‖critical i a-critical i c‖ ≤ M*‖critical k c‖ := by
  obtain ⟨C,y,G⟩ := fractions s b t p v
  obtain ⟨A,d,V,P,F⟩ := Pivot.reference s f b t u one_pos 1
  have h := one_pos.trans_le y
  have j := one_pos.trans_le V
  have o := one_pos.trans_le t
  refine ⟨C*(2*A)+T,d,by positivity,P,?_⟩
  intro k i a U Y I Q X W
  obtain ⟨m,_,J,N,E,K⟩ := F U Y
  have D : m ≤ i := by
    by_contra! z
    exact (E i z).not_ge (Q.trans (J.le.trans N))
  have L := K a ((mul_le_mul_of_nonneg_right (weights_mono c D) dist_nonneg).trans W)
  have Z : a ∈ ball c (proximity c k) :=
    mem_ball.mpr (X.trans_lt (mul_lt_of_lt_one_left (proximity_pos s.exceptional_mem.2 k) v))
  have n := gap_clear c k a Z m (Nat.lt_succ_of_le (D.trans I))
  have R := G U (D.trans I) I Q X
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr n)] at R
  have B : ‖critical m a‖ ≤ 2*A*‖critical k c‖ := by
    linarith only [norm_sub_norm_le (critical m a) (critical m c),L,N]
  linarith only [norm_sub_le (critical i a) (critical i c),Q,R,
    mul_le_mul_of_nonneg_left B h.le]
end Still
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
