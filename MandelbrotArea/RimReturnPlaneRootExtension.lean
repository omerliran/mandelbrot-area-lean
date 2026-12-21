module

public import MandelbrotArea.RimReturnPlaneRootSelect
public import MandelbrotArea.SurgeryRootFloorNearZeroSize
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
# A lower bound for future critical values at bounded expansion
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

/-- Bounded expansion into a small target is impossible after a
shallow post, even when the landing is later than the shielded time. -/
public theorem extension (b : 1 ≤ B) (t : 1 ≤ T) (u : 0 < K) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k m i j : ℕ} {L : ℝ}, 1 ≤ L → InfiniteReturns c →
      WideFlat.Shield c m ‖critical k c‖ B → i ≤ m → j+i+1 ≤ N*(m+1) →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      ‖deriv ((quad c)^[j]) (critical i c)‖ ≤ K*L →
      δ*‖critical k c‖ ≤ L*‖critical (j+i) c‖ := by
  let d := Real.sqrt (1/(B*scaleCost))
  let H := 256*scaleCost*(T^2*B)^2
  let V := 256*(N:ℝ)^OrbitPower.exponent
  have p := one_pos.trans_le b
  have q := one_pos.trans_le scale_one
  have z := one_pos.trans_le t
  have d₀ : 0 < d := by unfold d; positivity
  have h₀ : 0 < H := by unfold H; positivity
  have v₀ : 0 ≤ V := by unfold V; positivity
  let δ := min (d/16) (d/(V*K*H+1))
  have a : 0 < δ := lt_min (by positivity) (by positivity)
  have y : δ ≤ d/16 := min_le_left ..
  have Y : δ*(V*K*H+1) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨δ,a,?_⟩
  intro c k m i j L L₀ s w l J f g
  by_contra! U
  have r := norm_pos_iff.mpr (s.no_center k)
  have F (n) (n₀ : n ≤ m) : d*‖critical k c‖ ≤ ‖critical n c‖ := floor s p w n₀
  have E : 1 ≤ V*‖dyn c (j+i+1)‖ := by
    apply RootFloor.small_rate s.exceptional_mem.2 (r:=d*‖critical k c‖/4) _ J
    · linarith only [U,le_mul_of_one_le_left (norm_nonneg (critical (j+i) c)) L₀,mul_le_mul_of_nonneg_right y r.le]
    intro n n₀
    linarith only [F n (Nat.le_of_lt_succ n₀)]
  have D : ‖dyn c (i+1)‖ ≤ H :=
    PhaseTube.shielded_slope s.exceptional_mem.2
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b)
        (Revisit.later_shield (n:=i) (fun x e ↦ by
          obtain ⟨n,w₀,y₀⟩ := e
          exact w x ⟨n,w₀.trans l,y₀⟩) f)
  rw [Rescaling.critical_step] at D E
  rw [dyn_add,norm_mul] at E
  have Z : d*‖critical k c‖*‖dyn c i‖*2 ≤ H := by
    linarith only [D,mul_le_mul_of_nonneg_right (F i l) (norm_nonneg (dyn c i))]
  apply (show δ*V*K*H < d by linarith only [Y,a]).not_ge
  apply le_of_mul_le_mul_right _ r
  have f₀ : ‖critical (j+i) c‖ * ‖deriv ((quad c)^[j]) (critical i c)‖ ≤ δ*‖critical k c‖*K := by
    linarith only [mul_le_mul_of_nonneg_left g (norm_nonneg (critical (j+i) c)),
      mul_le_mul_of_nonneg_right U.le u.le]
  have X := mul_le_mul_of_nonneg_right Z (show 0 ≤ δ*V*K by positivity)
  apply le_of_mul_le_mul_left _ d₀
  linarith only [mul_le_mul_of_nonneg_left E (mul_pos d₀ (mul_pos d₀ r)).le,
    mul_le_mul_of_nonneg_left f₀
      (show 0 ≤ 2*d*d*‖critical k c‖*V*‖dyn c i‖ by positivity),
    mul_le_mul_of_nonneg_right X (mul_pos d₀ r).le]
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
