module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedSafe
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
# Choosing one sign for all tolerances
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

public lemma signed_close (c x y : ℂ) :
    ∃ o : ℂ, o^2 = 1 ∧ dist (o*x) y ^ 2 ≤ dist (quad c x) (quad c y) := by
  rw [separate]
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · refine ⟨1,one_pow _,?_⟩
    rw [one_mul,dist_eq_norm,pow_two]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨-1,by norm_num,?_⟩
  rw [dist_eq_norm,show -1*x-y = -(x+y) by ring,norm_neg,pow_two]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

namespace Matching
variable (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
include hw

public theorem signs :
    ∃ σ₁ : ι → ℂ, (∀ v, σ₁ v ^ 2 = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
        dist (σ₁ v * critical (I₀ v+(y₁ v).1) c) (critical (I₀ v) c) ≤
          ε*‖critical (I₀ v) c‖ := by
  choose σ₁ X D using fun v ↦ signed_close c (critical (I₀ v+(y₁ v).1) c) (critical (I₀ v) c)
  refine ⟨σ₁,X,?_⟩
  intro ε p
  obtain ⟨d,d₀,H⟩ := hw.local_turn
  let δ := min d (ε^2/37)
  have e : 0 < δ := by unfold δ;positivity
  filter_upwards [H,hw.base,hw.visits _ e 1] with v G B₀ V
  obtain ⟨_,b,i,_⟩ := B₀
  let L := α*‖critical (κ₀ v) c‖
  have O : dist (y₁ v).2 (critical (I₀ v+1) c) < δ*L^2 := V.2.2.2.2.2.1
  have J := G.change (critical (I₀ v+1) c) (by
    rw [dist_comm]
    exact O.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
  rw [critical_split,dist_comm (critical (I₀ v+1) c)] at J
  have A := D v
  change _ ≤ dist (critical (I₀ v + (y₁ v).1 + 1) c) (critical (I₀ v+1) c) at A
  rw [show I₀ v + (y₁ v).1 + 1 = I₀ v+1+(y₁ v).1 by omega] at A
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have R : L^2 ≤ ‖critical (I₀ v) c‖^2 := pow_le_pow_left₀ b.pos.le (b.earlier _ i) _
  linarith only [A,J,O,dist_triangle (critical (I₀ v+1+(y₁ v).1) c) (y₁ v).2
    (critical (I₀ v+1) c),mul_le_mul_of_nonneg_left R (sq_nonneg ε),
    mul_le_mul_of_nonneg_right (show δ ≤ ε^2/37 from min_le_right ..) (sq_nonneg L)]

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
