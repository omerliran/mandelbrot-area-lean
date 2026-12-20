module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedRoom
public import MandelbrotArea.RimReturnPlaneSeparatorMatchedSign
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
# Transferring neutral multipliers to the critical orbit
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
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

namespace Matching
variable (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
include hw

public theorem shifted :
    Tendsto (fun v ↦ ‖mulAt c (critical (I₀ v+1) c) (y₁ v).1‖) l (𝓝 1) := by
  let a := 1/(2*(m:ℝ))
  have o : 0 < a := hw.radius.1
  let C := 80/a^2
  have P : 0 < C := by unfold C;positivity
  apply Metric.tendsto_nhds.mpr
  intro ε u
  let δ := min (a/2) (ε/(C+1))
  have t : 0 < δ := by unfold δ;positivity
  have D : δ*(C+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  filter_upwards [hw.base,hw.visits _ t 1] with v W U
  obtain ⟨_,b,_,_,G⟩ := W
  obtain ⟨_,_,_,_,H,F,_⟩ := U
  let L := α*‖critical (κ₀ v) c‖
  have B₁ : 0 < L := b.pos
  have S : dist (critical (I₀ v+1) c) (y₁ v).2 < δ*L^2 := by rw [dist_comm];exact F
  have A : dist (critical (I₀ v+1) c) (y₁ v).2 < a*L^2/2 := by
    linarith only [S,mul_le_mul_of_nonneg_right (show δ ≤ a/2 from min_le_left ..)
      (sq_nonneg L)]
  have Y := disk_slope o hw.radius.2 b.pos (marked_disk G hw.level) A
  have V : dist (mulAt c (critical (I₀ v+1) c) (y₁ v).1) (mulAt c (y₁ v).2 (y₁ v).1)
      < C*δ := Y.trans_lt (mul_lt_mul_of_pos_left
        ((div_lt_iff₀ (by positivity : 0 < L^2)).mpr S) P)
  rw [Real.dist_eq,abs_lt]
  have J := abs_lt.mp (lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (by
    rwa [← dist_eq_norm] : ‖mulAt c (critical (I₀ v+1) c) (y₁ v).1 -
      mulAt c (y₁ v).2 (y₁ v).1‖ < C*δ))
  constructor <;> linarith only [J.1,J.2,H.repels,H.close,D,t]

public theorem guarded
    (f : ¬Ample c ∨ ∀ n : ℕ, ∀ᶠ v in l, I₀ v + n*(y₁ v).1 ≤ κ₀ v) :
    ∃ σ₁ : ι → ℂ, GuardedLag l c κ₀ I₀ (fun v ↦ I₀ v + (y₁ v).1) σ₁ := by
  obtain ⟨σ₁,S,H⟩ := hw.signs
  refine ⟨σ₁,?_,H,?_,?_,?_⟩
  · filter_upwards [hw.positive_period] with v g
    exact ⟨Nat.lt_add_of_pos_right g,S _⟩
  · intro β p q N
    simpa only [Nat.add_sub_cancel_left] using hw.room p q N (f.imp_right fun F ↦ F N)
  · intro N
    simpa only [Nat.add_sub_cancel_left] using hw.separate N
  · intro ε u
    simpa only [Nat.add_sub_cancel_left] using hw.roots u

end Matching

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
