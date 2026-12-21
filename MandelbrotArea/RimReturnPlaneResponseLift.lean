module

public import MandelbrotArea.RimReturnPlaneResponseBill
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
# Orbit displacement by a translated lift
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

public lemma source_growth (p : 0 < R)
    (H : InjOn ((quad c)^[n]) (ball c (16*R)))
    (U : t ≤ R/64) (V : dist x c ≤ t) :
    dist ((quad c)^[n] x) (critical n c) ≤ 2*t*‖dyn c n‖ := by
  have K := (physical_growth ((iterate_entire c n).mono (subset_univ _)) H (z:=x)
    (by linarith only [p,U,V])).1
  rw [← critical_eq,(state c c n).2.deriv] at K
  exact K.trans (mul_le_mul_of_nonneg_right (by linarith only [V]) (norm_nonneg _))

/-- Track a translated orbit on univalent disks, with a cost
calculated exclusively from the original parameter, the proposed
displacements and the parameter step. -/
public theorem lift (s : InfiniteReturns c) (p : 0 < R)
    (H : ∀ i ≤ n, InjOn ((quad c)^[i]) (ball c (16*R)))
    (U : cost c a Z n ≤ R/64) :
    ∃ x, (quad c)^[n] x = critical n a-Z n ∧ dist x c ≤ cost c a Z n := by
  induction n with
  | zero =>
    refine ⟨a-Z 0,rfl,?_⟩
    rw [cost,dist_eq_norm,sub_right_comm]
  | succ n ih =>
    have T := (increasing c a Z (Nat.le_succ n)).trans U
    obtain ⟨x,Q,W⟩ := ih (fun i l ↦ H i (l.trans (Nat.le_succ n))) T
    have E := translated Q (source_growth p (H n (Nat.le_succ n)) T W)
    let d := dist ((quad c)^[n+1] x) (critical (n+1) a-Z (n+1))
    have D : cost c a Z n+6*d*‖dyn c (n+1)‖⁻¹ ≤ cost c a Z (n+1) := by
      rw [cost]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left E (by norm_num)) (by positivity)) _
    have V := norm_pos_iff.mpr (s.nonzero (n+1))
    have L : 48*d/R*(3*‖dyn c (n+1)‖⁻¹) ≤ 1/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ p]
      linarith only [D,U,p,nonnegative c a Z n]
    obtain ⟨w,A,B₀,_⟩ := RootFloor.short_step p
      (show 0 < 3*‖dyn c (n+1)‖⁻¹ by positivity)
      (Linear.lower_bound s p (H _ le_rfl)) (x:=x) (by linarith only [T,W,p])
      (y:=critical (n+1) a-Z (n+1)) rfl L
    refine ⟨w,A,?_⟩
    change dist w x ≤ 2*(3*‖dyn c (n+1)‖⁻¹)*d at B₀
    linarith only [W,D,B₀,dist_triangle w x c]

public theorem error (s : InfiniteReturns c) (p : 0 < R)
    (H : ∀ i ≤ n, InjOn ((quad c)^[i]) (ball c (16*R)))
    (U : cost c a Z n ≤ R/64) :
    ‖critical n a-critical n c-Z n‖ ≤ 2*cost c a Z n*‖dyn c n‖ := by
  obtain ⟨x,Q,W⟩ := lift s p H U
  have K := source_growth p (H _ le_rfl) U W
  rwa [Q,dist_eq_norm,sub_right_comm] at K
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
