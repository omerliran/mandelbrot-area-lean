module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedRoots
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
# Separation through every fixed number of matched lags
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

public theorem separate (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ v in l,
      ∀ h ≤ N*(y₁ v).1, ∀ x, (quad c)^[h] x = 0 →
        ‖critical (I₀ v) c‖ ≤ K*dist (critical (I₀ v) c) x := by
  obtain ⟨r,R,G⟩ := hw.local_turn
  let ε := r/(64*(36^N)^2)
  have e : 0 < ε := by unfold ε;positivity
  have t := hw.height
  have U := one_pos.trans_le t
  let d := min 1 (ε/(2*(T/α)+3))
  have d₀ : 0 < d := by unfold d;positivity
  have D : d*(2*(T/α)+3) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have K := (one_le_div d₀).mpr (show d ≤ T/α from (min_le_left _ _).trans t)
  refine ⟨T/α/d,K,?_⟩
  filter_upwards [hw.base,hw.visits _ e N,G] with v W A V h J x Y
  obtain ⟨_,b,i,a,_⟩ := W
  have p := b.pos
  let L := α*‖critical (κ₀ v) c‖
  have o := hw.positive
  have X : ‖critical (I₀ v) c‖ ≤ T/α*L := by
    unfold L
    rwa [show T/α*(α*‖critical (κ₀ v) c‖) = T*‖critical (κ₀ v) c‖ by field_simp]
  by_cases n : h = 0
  · subst h
    have E : x = 0 := Y
    rw [E,dist_zero_right]
    exact le_mul_of_one_le_left (norm_nonneg _) K
  have n₀ : 0 < h := by omega
  suffices Z : d*L ≤ dist x (critical (I₀ v) c) by
    rw [dist_comm]
    apply X.trans
    calc
      _ = T/α/d * (d*L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left Z (one_pos.trans_le K).le
  by_contra! M
  have L₀ : ‖critical (I₀ v) c‖ ≤ (T/α+1)*L := by change 0 < L at p;linarith only [X,p]
  have K₀ := lift_disk (c:=c) p t (min_le_left ..) D L₀ M
  change dist (quad c x) (critical (I₀ v+1) c) < ε*L^2 at K₀
  have H₀ := V.nonzero (by positivity) N (y:=quad c x) (by
    change dist (quad c x) (y₁ v).2 < r*L^2/(32*(36^N)^2)
    rw [show r*L^2/(32*(36^N)^2) = 2*(ε*L^2) by unfold ε;ring]
    have E : dist (y₁ v).2 (critical (I₀ v+1) c) < ε*L^2 := A.2.2.2.2.2.1
    linarith only [K₀,E,dist_triangle_right (quad c x) (y₁ v).2 (critical (I₀ v+1) c)])
  apply point_nonzero H₀ (h-1) (by omega)
  rw [point,← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel n₀,Y]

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
