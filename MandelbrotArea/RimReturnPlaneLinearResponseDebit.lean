module

public import MandelbrotArea.RimReturnPlaneLinearResponseExact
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
# Translated orbit with an arbitrary starting point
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

namespace Tangent
open Coupling Concentration

/-- Upper bound on the distance moved in the original source disk
after translating the target at every time. -/
@[expose] public def debit (c a y : ℂ) (Z : ℕ → ℂ) : ℕ → ℝ
  | 0 => ‖(y-c)-Z 0‖
  | n+1 => debit c a y Z n + 6*(‖residual c a Z n‖ +
      4*debit c a y Z n*‖dyn c n‖*‖Z n‖)*‖dyn c (n+1)‖⁻¹

public lemma debit_nn (c a y : ℂ) (Z : ℕ → ℂ) (n : ℕ) : 0 ≤ debit c a y Z n := by
  induction n with
  | zero => rw [debit];exact norm_nonneg _
  | succ n ih => rw [debit];positivity

public lemma debit_mono (c a y : ℂ) (Z : ℕ → ℂ) : Monotone (debit c a y Z) := by
  apply monotone_nat_of_le_succ
  intro n
  have H := debit_nn c a y Z n
  rw [debit]
  exact le_add_of_nonneg_right (by positivity)

/-- Translate by Z before accumulating error. The dependence of
the new defect on the current error is linear. -/
public lemma displaced (q : (quad c)^[n] x = (quad a)^[n] y-Z n)
    (h : dist ((quad c)^[n] x) (critical n c) ≤ 2*t*‖dyn c n‖) :
    dist ((quad c)^[n+1] x) ((quad a)^[n+1] y-Z (n+1)) ≤
      ‖residual c a Z n‖ + 4*t*‖dyn c n‖*‖Z n‖ := by
  have E : (quad a)^[n+1] y-Z (n+1) - (quad c)^[n+1] x =
      residual c a Z n + 2*((quad c)^[n] x-critical n c)*Z n := by
    rw [iterate_succ_apply',iterate_succ_apply',q]
    unfold residual quad
    ring
  rw [dist_comm,dist_eq_norm,E]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_two]
  rw [dist_eq_norm] at h
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (Z n))]

/-- Track a displaced orbit on univalent disks, with a cost
calculated exclusively from the original parameter, the proposed
displacements, the initial state and the parameter step. -/
public theorem shifted_lift (s : InfiniteReturns c) (p : 0 < R)
    (H : ∀ i ≤ n, InjOn ((quad c)^[i]) (ball c (16*R)))
    (U : debit c a y Z n ≤ R/64) :
    ∃ x, (quad c)^[n] x = (quad a)^[n] y-Z n ∧ dist x c ≤ debit c a y Z n := by
  induction n with
  | zero =>
    refine ⟨y-Z 0,rfl,?_⟩
    rw [debit,dist_eq_norm,sub_right_comm]
  | succ n ih =>
    have T := (debit_mono c a y Z (Nat.le_succ n)).trans U
    obtain ⟨x,Q,W⟩ := ih (fun i l ↦ H i (l.trans (Nat.le_succ n))) T
    have E := displaced Q (source_growth p (H n (Nat.le_succ n)) T W)
    let d := dist ((quad c)^[n+1] x) ((quad a)^[n+1] y-Z (n+1))
    have D : debit c a y Z n+6*d*‖dyn c (n+1)‖⁻¹ ≤ debit c a y Z (n+1) := by
      rw [debit]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left E (by norm_num)) (by positivity)) _
    have V := norm_pos_iff.mpr (s.nonzero (n+1))
    have L : 48*d/R*(3*‖dyn c (n+1)‖⁻¹) ≤ 1/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ p]
      linarith only [D,U,p,debit_nn c a y Z n]
    obtain ⟨w,A,B₀,_⟩ := RootFloor.short_step p
      (show 0 < 3*‖dyn c (n+1)‖⁻¹ by positivity)
      (Linear.lower_bound s p (H _ le_rfl)) (x:=x) (by linarith only [T,W,p])
      (y:=(quad a)^[n+1] y-Z (n+1)) rfl L
    refine ⟨w,A,?_⟩
    change dist w x ≤ 2*(3*‖dyn c (n+1)‖⁻¹)*d at B₀
    linarith only [W,D,B₀,dist_triangle w x c]

public theorem shifted_error (s : InfiniteReturns c) (p : 0 < R)
    (H : ∀ i ≤ n, InjOn ((quad c)^[i]) (ball c (16*R)))
    (U : debit c a y Z n ≤ R/64) :
    ‖(quad a)^[n] y-critical n c-Z n‖ ≤ 2*debit c a y Z n*‖dyn c n‖ := by
  obtain ⟨x,Q,W⟩ := shifted_lift s p H U
  have K := source_growth p (H _ le_rfl) U W
  rwa [Q,dist_eq_norm,sub_right_comm] at K
end Tangent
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
