module

public import MandelbrotArea.RimReturnPlanePivotLog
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
# Matching all velocities to one small coefficient of a signed sum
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
namespace Pivot
open Revisit

/-- A reference with an arbitrarily small coefficient of its
signed sum. Its period can be an arbitrarily small fixed fraction
of the horizon. -/
public theorem anchor (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (N : ℕ) :
    ∃ A d : ℝ, 1 ≤ A ∧ 0 < d ∧ ∀ {k : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      ∃ m, N*(m+1) < k ∧ m < k ∧ T*‖critical k c‖ < ‖critical m c‖ ∧
        ‖critical m c‖ ≤ A*‖critical k c‖ ∧
        (∀ i < m, A*‖critical k c‖ < ‖critical i c‖) ∧
        ‖critical k c‖^2*‖velocity c m‖ ≤ ε*‖partialSum c (m+1)‖ := by
  let K := max (scaleCost*T^2) (4/ε)
  have y : scaleCost*T^2 ≤ K := le_max_left ..
  have z : 1 ≤ K :=
    (one_le_mul_of_one_le_of_one_le Rescaling.Span.scale_one (one_le_pow₀ t)).trans y
  obtain ⟨A,η,d,u,_,q,F⟩ := through s f b z (N+1)
  refine ⟨A,d,u,q,?_⟩
  intro k U Y
  have H : ∃ n, ‖critical n c‖ ≤ A*‖critical k c‖ :=
    ⟨k,le_mul_of_one_le_left (norm_nonneg _) u⟩
  let m := Nat.find H
  have J (i) (l : i < m) : A*‖critical k c‖ < ‖critical i c‖ :=
    lt_of_not_ge (Nat.find_min H l)
  have W := F U Y (h:=m) (fun i l _ ↦ J i l)
  have I : m ≤ (N+1)*(m+1) := by rw [Nat.succ_mul];omega
  have X (i) (h : i ≤ (N+1)*(m+1)) : T*‖critical k c‖ < ‖critical i c‖ := by
    by_contra! D
    obtain ⟨x,V,L⟩ := first_root s.exceptional_mem.2 i
    apply ((W i h).2 x V).not_ge
    refine L.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) D 2)
      (zero_le_one.trans Rescaling.Span.scale_one)).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right y (sq_nonneg _)
  have Q : (N+1)*(m+1) < k :=
    lt_of_not_ge fun l ↦ (X k l).not_ge (le_mul_of_one_le_left (norm_nonneg _) t)
  refine ⟨m,(Nat.mul_le_mul_right _ (Nat.le_succ N)).trans_lt Q,I.trans_lt Q,
    X m I,Nat.find_spec H,J,?_⟩
  have V := Linear.relative_scale (W m I).1 (W m I).2
  have G := (div_le_iff₀ e).mp (show 4/ε ≤ K from le_max_right ..)
  have D : ‖critical k c‖^2*‖dyn c m‖ ≤ ε*‖critical m c‖ := by
    linarith only [mul_le_mul_of_nonneg_left V e.le,
      mul_le_mul_of_nonneg_right G (show 0 ≤ ‖critical k c‖^2*‖dyn c m‖ by positivity)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.no_center m))
  rw [mul_assoc,reaction_product s]
  linarith only [mul_le_mul_of_nonneg_right D (norm_nonneg (partialSum c (m+1)))]
end Pivot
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
