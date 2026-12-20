module

public import MandelbrotArea.RimReturnPlaneSeparatorBranchAlive
public import MandelbrotArea.RimReturnPlaneSeparatorInverseStretch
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
# A bounded derivative ratio and a terminal inverse suffice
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

public lemma phase_cap (s : InfiniteReturns c) (I : i < k) (v : 0 < C)
    (W : ‖critical i c‖ ≤ T*‖critical k c‖)
    (J : ‖dyn c (k+1)‖ ≤ C*‖dyn c (i+1)‖) :
    ‖mulAt c (critical i c) (k-i)‖ ≤ C*T := by
  have p := norm_pos_iff.mpr (s.no_center k)
  have z := norm_pos_iff.mpr (no_short_of_out s.exceptional_mem.2 i).nonzero
  have E := dyn_tail c i (k-i)
  rw [Nat.add_sub_of_le I.le] at E
  rw [critical_step,critical_step,E,norm_mul] at J
  apply le_of_mul_le_mul_right _ (mul_pos p z)
  linarith only [J,mul_le_mul_of_nonneg_right W (mul_pos v z).le]

public lemma fraction_portion (s : InfiniteReturns c) (p : 0 < d) (q : d ≤ 1)
    (t : 1 ≤ T) (v : 0 < C) (y : Shielded c k B) (H : m+1+i=k)
    (W : ‖critical i c‖ ≤ T*‖critical k c‖)
    (J : ‖dyn c (k+1)‖ ≤ C*‖dyn c (i+1)‖)
    (L : Backward.Inverse c (critical k c) (critical i c) (k-i) (d*‖critical k c‖)) :
    Portion c k i m B T (min (d/(4*(C*T))) (d/(4*T))) := by
  have l : i < k := by omega
  have a := one_pos.trans_le t
  have r := norm_pos_iff.mpr (s.no_center k)
  have e := mul_pos p r
  have P := phase_cap s l v W J
  have K₁ := inverse_stretch e (Nat.sub_pos_of_lt l) L
  have X : d/(4*T) ≤ ‖mulAt c (critical i c) (k-i)‖ := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ r
    linarith only [K₁,mul_le_mul_of_nonneg_right W (norm_nonneg (mulAt c (critical i c) (k-i)))]
  obtain ⟨g,M₀,Z⟩ := L
  have D := M₀.slope (mem_ball_self (x:=(0:ℂ)) one_pos)
  rw [Z] at D
  have G : d/(4*(C*T))*‖critical k c‖ ≤ ‖deriv g 0‖/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [D,mul_le_mul_of_nonneg_right P (norm_nonneg (deriv g 0))]
  have A : ∀ x, dist x (critical i c) < d/(4*(C*T))*‖critical k c‖ →
      ‖(quad c)^[m+1] x/critical k c‖ ≤ 2 ∧ ∀ j ≤ m+1, (quad c)^[j] x ≠ 0 := by
    intro x A₀
    have U : x ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [Z,mem_ball]
      exact A₀.trans_le G
    obtain ⟨z,F,rfl⟩ := koebe_quarter M₀.ana M₀.inj U
    rw [show m+1=k-i by omega]
    exact inverse_alive s e M₀ (mul_le_of_le_one_left r.le q) F
  refine ⟨H,y,W,?_,?_,?_⟩
  · intro j h x E
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) r.le)
    exact le_of_not_gt fun g ↦ (A _ g).2 _ h E
  · intro z h
    apply (A _ ?_).1
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,mul_comm]
    exact mul_lt_mul_of_pos_right (h.trans_le (min_le_left ..)) r
  apply (min_le_right ..).trans
  rw [(state c (critical i c) (m+1)).2.deriv,show m+1=k-i by omega]
  exact X

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
