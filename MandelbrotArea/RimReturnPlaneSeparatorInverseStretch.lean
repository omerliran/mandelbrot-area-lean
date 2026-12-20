module

public import MandelbrotArea.RimReturnPlaneSeparatorInverseCost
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
# A derivative lower bound along an inverse branch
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

open Extension

public lemma omitted_origin (p : 0 < R) (H : Expansion.Pullback c y h R g) (e : 0 < h) :
    ‖deriv g 0‖ ≤ 4*‖g 0‖ := by
  by_contra! F
  have A : (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [mem_ball,dist_zero_left]
    linarith only [F]
  obtain ⟨u,X,D⟩ := koebe_quarter H.ana H.inj A
  have Q : mulAt c (g u) h ≠ 0 := by
    intro b
    have f := H.slope X
    rw [b,norm_zero,zero_mul] at f
    exact p.ne f
  exact point_nonzero Q 0 e D

public lemma inverse_stretch (p : 0 < R) (e : 0 < h) (H : Backward.Inverse c y x h R) :
    R ≤ 4*‖x‖*‖mulAt c x h‖ := by
  obtain ⟨g,F,rfl⟩ := H
  rw [mul_comm]
  exact (F.slope (mem_ball_self (x:=(0:ℂ)) one_pos)).symm.le.trans
    (mul_le_mul_of_nonneg_left (omitted_origin p F e) (norm_nonneg _))

public lemma slope_compare (s : InfiniteReturns c) (I : i < j) (Y : j ≤ k)
    (p : 0 < d) (t : 1 ≤ T) (o : 0 < α)
    (h : Base c k (α*‖critical k c‖)) (W : ‖critical i c‖ ≤ T*‖critical k c‖)
    (J : Backward.Inverse c (critical j c) (critical i c) (j-i) (d*‖critical k c‖)) :
    α*d*‖dyn c (i+1)‖ ≤ 4*T^2*‖dyn c (j+1)‖ := by
  have R := norm_pos_iff.mpr (s.no_center k)
  have U := one_pos.trans_le t
  have G : d ≤ 4*T*‖mulAt c (critical i c) (j-i)‖ := by
    apply le_of_mul_le_mul_right _ R
    linarith only [inverse_stretch (mul_pos p R) (Nat.sub_pos_of_lt I) J,
      mul_le_mul_of_nonneg_right W (norm_nonneg (mulAt c (critical i c) (j-i)))]
  have V : α*‖critical i c‖ ≤ T*‖critical j c‖ := by
    linarith only [mul_le_mul_of_nonneg_left W o.le,
      mul_le_mul_of_nonneg_left (h.earlier _ Y) U.le]
  have E := dyn_tail c i (j-i)
  rw [Nat.add_sub_of_le I.le] at E
  rw [critical_step,critical_step,E,norm_mul]
  have F := mul_le_mul V G p.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right F (norm_nonneg (dyn c i))]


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
