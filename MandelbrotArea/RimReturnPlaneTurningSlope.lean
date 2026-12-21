module

public import MandelbrotArea.RimReturnPlaneTurningCollision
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
# Linear motion on separate parameter scales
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

/-- Under first-order collapse, every bounded visit has small linear
displacement on its own parameter disk. The smallness threshold is
independent of the depth and of the radius used. -/
public theorem slope_bound (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (e : 0 < ε) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ {k i : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → Small c k η → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      R*‖deriv (critical i) c‖ ≤ ε*‖critical k c‖ := by
  have a := one_pos.trans_le t
  have l : 0 < L+2 := by linarith only [u]
  let τ := ε/(T*(L+2))
  have q : 0 < τ := div_pos e (mul_pos a l)
  have z : 0 < 1+Real.log T := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg t)
  obtain ⟨A,d,δ,_,j,h,H⟩ := Mass.reference s f b q T
  refine ⟨min δ (τ/(1+Real.log T)),d,lt_min h (div_pos q z),j,?_⟩
  intro k i R U Y G I Q y D W
  have r := norm_pos_iff.mpr (s.no_center k)
  have p := proximity_pos s.exceptional_mem.2 k
  obtain ⟨P,o,Z,X⟩ := G
  obtain ⟨m,_,N,E,_,J⟩ := H U Y ⟨P,o,Z.trans (min_le_left ..),X⟩
  have m₀ : m ≤ i := le_of_not_gt fun g ↦ E.not_ge ((N _ g.le).trans Q)
  have C : R*‖partialSum c (m+1)‖ ≤ L*‖critical k c‖^2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (partialSum_le (Nat.succ_le_succ m₀)) y.le).trans W
  have F : R*(‖critical k c‖^2/proximity c k) ≤ ‖critical k c‖^2 := by
    rw [← mul_div_assoc,div_le_iff₀ p,mul_comm]
    exact mul_le_mul_of_nonneg_left D (by positivity)
  have K : R*‖velocity c k‖ ≤ τ*(L+1) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos r)
    linarith only [mul_le_mul_of_nonneg_left J y.le,
      mul_le_mul_of_nonneg_left (add_le_add C F) q.le]
  have V := Small.velocity_bound (c:=c) (k:=k) (ε:=min δ (τ/(1+Real.log T)))
    ⟨P,o,Z,X⟩ s I t (by rwa [Moment.point,norm_div,div_le_iff₀ r])
  have V' : R*‖velocity c i - velocity c k‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right D (norm_nonneg _)).trans
      (V.trans ((le_div_iff₀ z).mp (min_le_right ..)))
  have J' : R*‖velocity c i‖ ≤ τ*(L+2) := by
    linarith only [K,V',mul_le_mul_of_nonneg_left
      (norm_sub_norm_le (velocity c i) (velocity c k)) y.le]
  rw [velocity,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (s.no_center i))] at J'
  refine J'.trans ((mul_le_mul_of_nonneg_left Q (mul_pos q l).le).trans_eq ?_)
  unfold τ
  field_simp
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
