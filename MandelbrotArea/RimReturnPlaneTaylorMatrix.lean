module

public import MandelbrotArea.RimReturnPlaneTaylorKernel
public import MandelbrotArea.SurgeryFlightResponseLine
public import MandelbrotArea.SurgeryFlightResponseDouble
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
# Polynomial subtraction for the actual orbit matrices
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
open FlightResponse (kernel polesAt)

public lemma convert_pair (a b : ℂ) (q : x ≠ 0) (v : u ≠ 0) :
    (fun z ↦ kernel a b (u*z/x)) =
      pair (b*(x/u)^2) ((b-a)*(x/u)) (x/u) := by
  funext z
  have j : 1-u*z/x = -(z-x/u)*u/x := by field_simp;ring
  by_cases f : z-x/u = 0
  · simp [pair,kernel,j,f]
  rw [kernel,pair,j]
  field_simp
  ring

public lemma matrix_weight (a b : ℂ) (q : x ≠ 0) (v : u ≠ 0) (N : ℕ) :
    weight (b*(x/u)^2) ((b-a)*(x/u)) (x/u) N =
      (‖b‖+‖b-a‖)*(‖u‖/‖x‖)^(N+1) := by
  have i := norm_pos_iff.mpr q
  have j := norm_pos_iff.mpr v
  rw [weight,norm_mul,norm_pow,norm_mul,mul_div_cancel_right₀ _
    (pow_ne_zero 2 (norm_pos_iff.mpr (div_ne_zero q v)).ne'),
    mul_div_cancel_right₀ _ (norm_pos_iff.mpr (div_ne_zero q v)).ne',norm_div]
  rw [div_eq_mul_inv,← inv_pow,inv_div]

public lemma matrix (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (p : ∀ j < i, ‖g₀ j‖ ≤ 4096*A/‖dyn c (j+1)‖)
    (q : ∀ j < i, ‖g₁ j‖ ≤ 4096*A/‖dyn c (j+1)‖) (N : ℕ) :
    Tame c k (polesAt c k i g₀ g₁) N (12288*A*High.energy c k (N+1)) := by
  let D := fun j ↦ 12288*A*High.atom c k j (N+1)
  have v := Ω.returns.no_center k
  have g := one_pos.trans_le Ω.norm
  have m : (∑ j ∈ Finset.range i, D j) ≤ 12288*A*High.energy c k (N+1) := by
    simp only [D,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (High.part c l (N+1)) (by positivity)
  refine Tame.mono (total (I:=Finset.range i) (D:=D)
    (Y:=fun j z ↦ kernel (g₀ j) (g₁ j) (critical k c*z/critical j c)) ?_) m
  intro j t
  have d := Finset.mem_range.mp t
  have a := Ω.returns.no_center j
  rw [convert_pair _ _ a v]
  apply (pole _ _ N j (d.le.trans l) (div_ne_zero a v)).mono
  rw [matrix_weight _ _ a v]
  have i : ‖g₁ j‖+‖g₁ j-g₀ j‖ ≤ 12288*A/‖dyn c (j+1)‖ := by
    rw [mul_div_assoc]
    have m := p _ d
    have n := q _ d
    rw [mul_div_assoc] at m n
    linarith only [m,n,norm_sub_le (g₁ j) (g₀ j)]
  unfold D High.atom
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right i (by positivity)

@[expose] public def allowance (c : ℂ) (k : ℕ) (A : ℝ) (N : ℕ) :=
  12288*A*High.energy c k (N+1) + (2+A)

@[expose] public def corrected (c : ℂ) (k : ℕ) (F : ℂ → ℂ) (a z : ℂ) :=
  zoom (critical k c) F z + critical k c*a/z

public lemma centre_section (Ω : Source c k r ρ A B δ) (l : i ≤ k) (a : ℂ) (q : ‖a‖ ≤ 2)
    (N : ℕ) : Tame c k (fun z ↦ a/z^2+(critical k c/critical i c)/z) N (2+A) := by
  have h : ‖critical k c/critical i c‖ ≤ A := by
    rw [norm_div,Ω.final,div_le_iff₀ (norm_pos_iff.mpr (Ω.returns.no_center _))]
    exact Ω.earlier _ l
  have d := (centre c k a _ N).mono (add_le_add q h)
  unfold pair at d
  simpa only [sub_zero] using d

public lemma simple (Ω : Source c k r ρ A B δ) (l : i ≤ k) (N : ℕ) :
    Tame c k (corrected c k (Ratio.field c i) (velocity c i)) N (allowance c k A N) := by
  have a := one_pos.trans_le Ω.norm
  have Z : ∀ j < i, ‖(0:ℕ → ℂ) j‖ ≤ 4096*A/‖dyn c (j+1)‖ := by
    intro j _
    rw [Pi.zero_apply,norm_zero]
    positivity
  have h := matrix Ω l (fun j _ ↦ FlightResponse.line_bound Ω l j) Z N
  have w := centre_section Ω l 0 (by norm_num) N
  simp only [zero_div,zero_add] at w
  unfold corrected
  simp only [FlightResponse.identity Ω.returns]
  exact h.add w

public lemma double (Ω : Source c k r ρ A B δ) (l : i ≤ k) (q : Chain c i β₀) (N : ℕ) :
    Tame c k (corrected c k (form c i β₀) (rate c i)) N (allowance c k A N) := by
  have h := matrix Ω l (fun _ d ↦ FlightResponse.residue_bound Ω l q d)
    (fun _ d ↦ FlightResponse.square_bound Ω (d.le.trans l)) N
  have w := centre_section Ω l 2 (by norm_num) N
  unfold corrected
  simp only [FlightResponse.form_identity Ω.returns q]
  exact h.add w

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
