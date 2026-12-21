module

public import MandelbrotArea.RimReturnPlaneCouplingBudget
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
# Initial discrepancy without absolute derivative weights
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

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Coupling

/-- The initial derivative discrepancy after a close pair. There
is no expansion assumption and no lower derivative assumption. -/
public theorem base (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (o : 0 < θ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B →
      0 < K → ‖critical k c‖^2 * speeds c k ≤ K →
      θ*‖critical k c‖^2 ≤ K*proximity c k → i ≤ j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      ‖deriv (critical (i+1)) c-deriv (critical (j+1)) c‖ ≤ ε*K := by
  have u := one_pos.trans_le t
  let γ := ε/(4*T^2)
  have p : 0 < γ := by unfold γ;positivity
  have F : γ*(4*T^2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨d,q,G⟩ := uniform_flat s f b t (by norm_num : (0:ℝ)<1) (mul_pos p o)
  refine ⟨min d (ε/(8*T)),by positivity,?_⟩
  intro k i j K U a A H I J X Y Z
  have A₀ : ‖critical k c‖^2 * ‖velocity c j‖ ≤ K :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun j ↦ ‖velocity c j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le J)))
      (sq_nonneg _)).trans A
  rcases I.eq_or_lt with rfl|I
  · rw [sub_self,norm_zero];exact (mul_pos e a).le
  have R := (G U I J X (by
    rw [dist_comm]
    exact Z.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _)))).1
  have D : ‖critical k c‖^2 * ‖velocity c i-velocity c j‖ ≤ γ*K := by
    rw [norm_sub_rev]
    apply le_of_mul_le_mul_left _ o
    linarith only [mul_le_mul_of_nonneg_right H
      (norm_nonneg (velocity c j-velocity c i)),mul_le_mul_of_nonneg_left R.le a.le]
  have W : ‖critical i c ^ 2 - critical j c ^ 2‖ ≤ ε/4*‖critical k c‖^2 := by
    rw [sq_sub_sq,norm_mul,← dist_eq_norm]
    have P := (le_div_iff₀ (by positivity : 0 < 8*T)).mp
      (min_le_right d (ε/(8*T)))
    have V : ‖critical i c+critical j c‖ ≤ 2*T*‖critical k c‖ := by
      linarith only [norm_add_le (critical i c) (critical j c),X,Y]
    rw [mul_comm (‖critical i c + critical j c‖)]
    apply (mul_le_mul Z V (norm_nonneg _) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right P (sq_nonneg ‖critical k c‖)]
  rw [pressure s,pressure s,add_sub_add_right_eq_sub,
    show 2*critical i c^2*velocity c i-2*critical j c^2*velocity c j =
      2*critical i c^2*(velocity c i-velocity c j)+
      2*(critical i c^2-critical j c^2)*velocity c j by ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_two,norm_pow]
  have V := pow_le_pow_left₀ (norm_nonneg _) X 2
  rw [mul_pow] at V
  linarith only [mul_le_mul_of_nonneg_right V (norm_nonneg (velocity c i-velocity c j)),
    mul_le_mul_of_nonneg_right W (norm_nonneg (velocity c j)),
    mul_le_mul_of_nonneg_left D (sq_nonneg T),mul_le_mul_of_nonneg_left A₀ e.le,
    show γ*(4*T^2)*K=ε*K by rw [F]]
end Coupling
end Allowance
end Intervals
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
