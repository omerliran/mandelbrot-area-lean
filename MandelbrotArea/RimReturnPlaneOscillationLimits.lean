module

public import MandelbrotArea.RimReturnPlaneOscillationGrowth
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
# Control of both derivatives and the total weight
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

/-- The second label sees a fixed fraction of the total weight. -/
public theorem limits (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ γ μ A d : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < μ ∧ 1 ≤ A ∧ 0 < d ∧ d ≤ 1 ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        μ ≤ ‖critical k c‖*‖dyn c i‖ ∧ (1+γ)*‖dyn c i‖ ≤ ‖dyn c j‖ ∧
        ‖critical k c‖*‖dyn c j‖ ≤ A ∧ μ*weights c k ≤ weights c j := by
  obtain ⟨γ,θ,d,a,w,l,r,G⟩ := growth s f b t u p v e
  have t₁ : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨δ,σ,h,q,H⟩ := RootFloor.first_mass b t₁ l
  have o := one_pos.trans_le t₁
  have z := one_pos.trans_le (one_le_mul_of_one_le_of_one_le b scale_one)
  let C := B*scaleCost*(256*scaleCost*(T^2*B)^2)
  refine ⟨γ,min (θ/(2*(T+1))) σ,max 1 C,min 1 (min d δ),a,w,
    lt_min (by positivity) q,le_max_left ..,lt_min one_pos (lt_min r h),min_le_left ..,?_⟩
  intro k i j R P
  obtain ⟨E,V⟩ := G (relax P ((min_le_right ..).trans (min_le_left ..)))
  have X := left P (min_le_left ..)
  have Z := norm_pos_iff.mpr (s.no_center k)
  refine ⟨(min_le_left ..).trans ?_,V,le_trans ?_ (le_max_right ..),
    le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (weights_pos c k).le) ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*(T+1))]
    rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at E
    linarith only [E,mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c i))]
  · have K := PhaseTube.shielded_slope s.exceptional_mem.2
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b)
      (transfer_shield P.shield P.last P.bound)
    rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at K
    unfold C
    linarith only [mul_le_mul_of_nonneg_left K z.le,
      mul_le_mul_of_nonneg_right (Pivot.floor s b P.shield P.last) (norm_nonneg (dyn c j)),
      mul_nonneg Z.le (norm_nonneg (dyn c j))]
  apply H s P.shield P.first P.last _ _ _ (Or.inl E)
  · rwa [Moment.point,norm_div,div_le_iff₀ Z]
  · rw [Moment.point,norm_div,div_le_iff₀ Z]
    exact P.bound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) Z.le)
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ Z,dist_comm]
  exact (relax P ((min_le_right ..).trans (min_le_right ..))).gap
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
