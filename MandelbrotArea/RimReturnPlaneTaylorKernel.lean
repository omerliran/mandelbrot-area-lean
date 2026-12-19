module

public import MandelbrotArea.RimReturnPlaneTaylorData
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
import Mathlib.Tactic.GCongr

/-!
# Exact remainders for a pair of principal parts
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
@[expose] public def pair (a b x z : ℂ) := a/(z-x)^2 + b/(z-x)

@[expose] public def series (a b x : ℂ) (j : ℕ) :=
  ((j+1:ℂ)*a/x - b)/x^(j+1)

@[expose] public def weight (a b x : ℂ) (N : ℕ) :=
  (‖a‖/‖x‖^2 + ‖b‖/‖x‖)/‖x‖^(N+1)

public lemma remainder (a b : ℂ) (m : ℕ) (q : x ≠ 0) (p : z-x ≠ 0) :
    pair a b x z - (∑ j ∈ Finset.range m, series a b x j*z^j) =
      z^m/x^m*pair a (b-m*a/x) x z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,series,pair,pair,Nat.cast_succ,pow_succ,pow_succ]
    field_simp
    ring

public lemma relative (p : 1 ≤ t) (m : ‖z‖ ≤ t) (d : 1/t ≤ ‖z-x‖) :
    ‖x‖/‖z-x‖ ≤ 1+t^2 := by
  have j := one_pos.trans_le p
  rw [div_le_iff₀ ((by positivity : 0 < 1/t).trans_le d)]
  rw [div_le_iff₀ j] at d
  linarith only [m,norm_le_norm_sub_add x z,norm_sub_rev x z,
    mul_le_mul_of_nonneg_right d j.le]

private lemma rational {X Z A B : ℝ} (N : ℕ) (t₀ : 1 ≤ t)
    (x : 0 < X) (z : 0 < Z) (a : 0 ≤ A) (b : 0 ≤ B)
    (d : X/Z ≤ 1+t^2) :
    A/Z^2 + (B+(N+1:ℝ)*A/X)/Z ≤
      (1+t^2)*(1+t^2+(N+1:ℝ))*(A/X^2+B/X) := by
  have y : 1 ≤ 1+t^2+(N+1:ℝ) := by
    linarith only [sq_nonneg t,Nat.cast_nonneg (α:=ℝ) N]
  calc
    _ = ((X/Z)^2+(X/Z)*(N+1:ℝ))*(A/X^2)+(X/Z)*(B/X) := by field_simp; ring
    _ ≤ ((1+t^2)^2+(1+t^2)*(N+1:ℝ))*(A/X^2)+(1+t^2)*(B/X) := by
      gcongr
    _ ≤ ((1+t^2)^2+(1+t^2)*(N+1:ℝ))*(A/X^2)+
        ((1+t^2)*(1+t^2+(N+1:ℝ)))*(B/X) := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) y
    _ = _ := by ring

public lemma shifted (N : ℕ) (p : 1 ≤ t) (d : ‖x‖/‖z-x‖ ≤ 1+t^2)
    (q : x ≠ 0) (e : z-x ≠ 0) (a b : ℂ) :
    ‖pair a (b-↑(N+1)*a/x) x z‖ ≤
      (1+t^2)*(1+t^2+(N+1:ℝ))*(‖a‖/‖x‖^2+‖b‖/‖x‖) := by
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_pow]
  apply le_trans _ (rational N p (norm_pos_iff.mpr q) (norm_pos_iff.mpr e)
    (norm_nonneg _) (norm_nonneg _) d)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have D := norm_sub_le b ((↑(N+1):ℂ)*a/x)
  rw [norm_div,norm_mul,Complex.norm_natCast] at D
  simpa only [Nat.cast_add,Nat.cast_one] using D

public lemma post (a b : ℂ) (N : ℕ) (q : x ≠ 0)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ z, TestedOn c k t z → 1/t ≤ ‖z-x‖) :
    Tame c k (pair a b x) N (weight a b x N) := by
  have u : ∀ t : ℝ, 1 ≤ t → ∀ z, TestedOn c k t z → z-x ≠ 0 := by
    intro t p z m
    exact norm_pos_iff.mp ((one_div_pos.mpr (one_pos.trans_le p)).trans_le (h t p z m))
  refine ⟨by unfold weight; positivity,?_,fun i ↦ series a b x i.val,?_⟩
  · intro t p z m
    have d := u t p z m
    have A : AnalyticAt ℂ (fun z ↦ z-x) z := analyticAt_id.sub analyticAt_const
    exact (analyticAt_const.div (A.pow _) (pow_ne_zero 2 d)).add (analyticAt_const.div A d)
  intro t p z m
  have e := u t p z m
  have S : poly (fun i : Fin (N+1) ↦ series a b x i.val) z =
      ∑ i ∈ Finset.range (N+1), series a b x i*z^i :=
    Fin.sum_univ_eq_sum_range (fun i ↦ series a b x i*z^i) (N+1)
  rw [S,remainder a b _ q e,norm_mul,norm_div,norm_pow,norm_pow]
  have i := relative p m.2.1 (h _ p _ m)
  have V := mul_le_mul
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) m.2.1 (N+1))
      (pow_nonneg (norm_nonneg x) (N+1))) (shifted N p i q e a b)
    (norm_nonneg _) (by have := one_pos.trans_le p; positivity)
  apply V.trans
  unfold majorant weight
  exact le_of_eq (by ring)

public lemma pole (a b : ℂ) (N : ℕ) (i : ℕ) (v : i ≤ k)
    (q : critical i c / critical k c ≠ 0) :
    Tame c k (pair a b (critical i c / critical k c)) N
      (weight a b (critical i c / critical k c) N) := by
  apply post a b N q
  intro t _ z m
  rw [← dist_eq_norm,dist_comm]
  exact m.2.2 i v

public lemma centre (c : ℂ) (k : ℕ) (a b : ℂ) (N : ℕ) :
    Tame c k (pair a b 0) N (‖a‖+‖b‖) := by
  have u : ∀ t : ℝ, 1 ≤ t → ∀ z, TestedOn c k t z → z ≠ 0 := by
    intro t p z m
    exact norm_pos_iff.mp ((one_div_pos.mpr (one_pos.trans_le p)).trans_le m.1)
  refine ⟨by positivity,?_,0,?_⟩
  · intro t p z m
    have d := u t p z m
    unfold pair
    simp only [sub_zero]
    exact (analyticAt_const.div (analyticAt_id.pow _) (pow_ne_zero 2 d)).add
      (analyticAt_const.div analyticAt_id d)
  intro t p z m
  have t₀ := one_pos.trans_le p
  have d := norm_pos_iff.mpr (u t p z m)
  have l : ‖z‖⁻¹ ≤ t := by rw [← one_div]; exact (one_div_le d t₀).mpr m.1
  have e : t^2 ≤ majorant N t := by
    apply le_trans (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1))
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p (n:=N+1))).trans
      (le_mul_of_one_le_right (by positivity) (by
        linarith only [sq_nonneg t,Nat.cast_nonneg (α:=ℝ) N]))
  simp only [pair,poly,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_pow,div_eq_mul_inv,div_eq_mul_inv,← inv_pow,
    mul_add,mul_comm _ ‖a‖,mul_comm _ ‖b‖]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) l 2).trans e) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (l.trans ((by nlinarith : t ≤ t^2).trans e)) (norm_nonneg _))

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
