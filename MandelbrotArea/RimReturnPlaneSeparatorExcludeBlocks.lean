module

public import MandelbrotArea.RimReturnPlaneSeparatorSignedPasses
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
# Clearance on a growing number of blocks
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

namespace GuardedLag

/-- A forbidden preimage near the start of a single block would be
needed for a zero during any of the controlled blocks. -/
public lemma exclude_blocks (h : o^2 = 1) (u : critical i a ≠ 0)
    (b : 1 ≤ K)
    (H : ∀ t : ℕ, 0 < t → t ≤ Q → ∀ x, (quad a)^[t] x = 0 →
      ‖critical i a‖ ≤ K * dist (critical i a) x)
    (g : ∀ m : ℕ, 0 < m → m ≤ N →
      dist (o*(critical (i+m*Q) a / critical i a)) 1 < 1/K) :
    ∀ n, i ≤ n → n ≤ i+(N+1)*Q → critical n a ≠ 0 := by
  have A : 0 < ‖critical i a‖ := norm_pos_iff.mpr u
  have p := one_pos.trans_le b
  have V (m : ℕ) (e : m ≤ N) (j : ℕ) (c₀ : 0 < j) (c₁ : j ≤ Q) :
      critical (i+m*Q+j) a ≠ 0 := by
    intro z
    by_cases l : m = 0
    · subst m
      simp only [zero_mul,add_zero] at z
      have X := H j c₀ c₁ _ ((critical_split a i j).trans z)
      rw [dist_self,mul_zero] at X
      exact A.not_ge X
    have G := g m (Nat.pos_of_ne_zero l) e
    have X := H j c₀ c₁ (o*critical (i+m*Q) a) (by
      rw [signed_iter h c₀,critical_split,z])
    rw [dist_comm,dist_eq_norm] at X
    rw [dist_eq_norm,← mul_div_assoc,div_sub_one u,norm_div] at G
    have D := (div_lt_div_iff₀ A p).mp G
    linarith only [D,X]
  intro n L W
  by_cases O : n = i
  · exact O.symm ▸ u
  have Y : ∀ m ≤ N, ∀ n, i < n → n ≤ i+(m+1)*Q → critical n a ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _ n l r
      rw [zero_add,one_mul] at r
      simpa only [zero_mul,add_zero,Nat.add_sub_of_le l.le] using
        V 0 (Nat.zero_le _) (n-i) (by omega) (by omega)
    | succ m ih =>
      intro D n l r
      by_cases E : n ≤ i+(m+1)*Q
      · exact ih (by omega) _ l E
      rw [Nat.succ_mul (m+1)] at r
      have Z := V (m+1) D (n-(i+(m+1)*Q)) (by omega) (by omega)
      rwa [Nat.add_sub_of_le (le_of_not_ge E)] at Z
  exact Y N le_rfl n (by omega) W

end GuardedLag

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
