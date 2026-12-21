module

public import MandelbrotArea.RimReturnPlaneAllowanceSpeeds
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
# A collision estimate with no nearest-center hypothesis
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

/-- Remove the nearest-center term from the collision inequality.
Any estimate using disjoint intervals can be substituted, at any
choice of radii satisfying the two moments. -/
public theorem flat (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (v : 1 < A) (e : 0 < ε) (C : ℝ) :
    ∃ L δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
      Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      ∃ h < k, (∀ m ≤ h, ‖critical h c‖ ≤ ‖critical m c‖) ∧
        C*‖critical k c‖ < ‖critical h c‖ ∧ ‖critical h c‖ ≤ L*‖critical k c‖ ∧
        ∀ {F : ℕ → ℝ} {K : ℝ}, Fits c k k 1 F → Controls c k K F →
        ∀ n ≤ k, ∀ M : ℝ, 1 ≤ M → ‖Moment.point c k n‖ ≤ M →
          ‖critical k c‖^2*‖velocity c n‖ ≤ ε*(‖partialSum c (h+1)‖ +
            (1+Real.log M)*K) := by
  obtain ⟨γ,g,P⟩ := disk b
  obtain ⟨L,d,l,y,H⟩ := Mass.absolute s f b t p v (lt_min e (mul_pos e g)) C
  refine ⟨L,d,l,y,?_⟩
  intro k i j U J Q
  obtain ⟨h,D,A₀,W,X,G⟩ := H U J Q
  refine ⟨h,D,A₀,W,X,?_⟩
  intro F K m r n I M a u
  have z := proximity_pos s.exceptional_mem.2 k
  have Z : γ*(‖critical k c‖^2/proximity c k) ≤ K := by
    rw [← mul_div_assoc,div_le_iff₀ z]
    exact (P s U le_rfl m r).le
  have B₀ := add_nonneg zero_le_one (Real.log_nonneg a)
  apply (G n I M a u).trans
  rw [mul_add,mul_add ε]
  apply add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_right (min_le_right ε (ε*γ))
    (mul_nonneg B₀ (div_nonneg (sq_nonneg _) z.le))).trans
  linarith only [mul_le_mul_of_nonneg_left Z (mul_nonneg e.le B₀)]

public lemma zero_fit (s : InfiniteReturns c) (q : 0 < K)
    (a : ‖critical k c‖^2 * speeds c k ≤ K) (u : ‖critical k c‖^2 * moment c k ≤ K^2) :
    Fits c k k 1 (fun i ↦ K⁻¹*gap c 0 i) := by
  refine ⟨fun _ ↦ mul_nonneg (inv_pos.mpr q).le (norm_nonneg _),?_,?_⟩
  · rw [amount_scale,mul_left_comm,inv_mul_le_iff₀ q,mul_one]
    simpa only [amount,ratio_zero s,speeds] using a
  rw [charge_scale,mul_left_comm,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  simpa only [chargeSum,ratio_zero s,gap,Pi.zero_apply,sub_zero,moment] using u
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
