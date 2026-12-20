module

public import MandelbrotArea.RimReturnPlaneSeparatorCoalesce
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
# A derivative sum needed to reach zero near the critical value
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

/-- A bound on the separation after one step. -/
public lemma step_distance (c x y : ℂ) :
    dist (quad c x) (quad c y) ≤ 2*‖y‖*dist x y + dist x y ^ 2 := by
  rw [separate,dist_eq_norm]
  have H : ‖x+y‖ ≤ 2*‖y‖+‖x-y‖ := by
    linarith only [norm_add_le x y,norm_sub_norm_le x y]
  linarith only [mul_le_mul_of_nonneg_right H (norm_nonneg (x-y))]

@[expose] public def mass (c : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖dyn c i‖

public lemma mass_step (c : ℂ) (n : ℕ) : mass c (n+1) = mass c n + ‖dyn c n‖ :=
  Finset.sum_range_succ _ _

public lemma mass_mono (c : ℂ) : Monotone (mass c) :=
  monotone_nat_of_le_succ fun i ↦ by rw [mass_step];exact le_add_of_nonneg_right (norm_nonneg _)

/-- Before a first small orbit value, the sum of derivatives controls
the nonlinear error, with one uniform constant in the whole prefix. -/
public theorem stay (p : 0 < A) (b : 1 ≤ C) (v : 0 < r)
    (x : dist y c ≤ C*r^2)
    (g : r*mass c (n+1) ≤ A)
    (e : ∀ i ≤ n, 2*C*A*r < ‖critical i c‖) :
    A*dist ((quad c)^[n] y) (critical n c) ≤ C*r^2*‖dyn c n‖*(A+r*mass c n) := by
  have q := one_pos.trans_le b
  induction n with
  | zero =>
    rw [show critical 0 c = c from rfl,iterate_zero_apply,show dyn c 0 = 1 from rfl,
      norm_one,show mass c 0 = 0 by simp [mass],mul_zero,add_zero,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right x p.le
  | succ n ih =>
    have G : r*mass c (n+1) ≤ A :=
      (mul_le_mul_of_nonneg_left (mass_mono c (Nat.le_succ _)) v.le).trans g
    have H := ih G (fun i h ↦ e i (by omega))
    let X := dist ((quad c)^[n] y) (critical n c)
    have D := norm_nonneg (dyn c n)
    have E : X ≤ 2*C*r^2*‖dyn c n‖ := by
      apply le_of_mul_le_mul_left _ p
      have Q := (mul_le_mul_of_nonneg_left (mass_mono c (Nat.le_succ _)) v.le).trans G
      unfold X
      linarith only [H,mul_le_mul_of_nonneg_left Q
        (show 0 ≤ C*r^2*‖dyn c n‖ by positivity)]
    rw [iterate_succ_apply',show critical (n+1) c = quad c (critical n c) from rfl,
      Rescaling.critical_step,mass_step]
    apply (mul_le_mul_of_nonneg_left (step_distance c _ _) p.le).trans
    change A*(2*‖critical n c‖*X + X^2) ≤ _
    have I : A*X ≤ C*r^2*‖dyn c n‖*(A+r*mass c n) := H
    linarith only [mul_le_mul_of_nonneg_left I (norm_nonneg (critical n c)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (show 0 ≤ X from dist_nonneg) E 2) p.le,
      mul_le_mul_of_nonneg_right (e n (by omega)).le
        (show 0 ≤ C*r^3*‖dyn c n‖^2 by positivity)]

public theorem root_forces (p : 0 < A) (b : 1 ≤ C) (v : 0 < r)
    (x : dist y c ≤ C*r^2) (a : (quad c)^[n] y = 0)
    (g : r*mass c (n+1) ≤ A) : ∃ i ≤ n, ‖critical i c‖ ≤ 2*C*A*r := by
  by_contra! e
  have H := stay p b v x g e
  rw [a,dist_zero_left] at H
  have D := norm_nonneg (dyn c n)
  rw [mass_step] at g
  have M : 0 ≤ mass c n := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have Q : r*mass c n ≤ A := by linarith only [g,mul_nonneg v.le D]
  have Y : r*‖dyn c n‖ ≤ A := by linarith only [g,mul_nonneg v.le M]
  linarith only [H,mul_le_mul_of_nonneg_left Q (show 0 ≤ C*r^2*‖dyn c n‖ by positivity),
    mul_le_mul_of_nonneg_left Y (show 0 ≤ C*r*A by positivity),mul_lt_mul_of_pos_left (e n le_rfl) p]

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
