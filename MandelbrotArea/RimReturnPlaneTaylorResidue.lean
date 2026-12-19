module

public import MandelbrotArea.RimReturnPlaneTaylorVelocity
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
# Recovering a simple residue in a relative velocity test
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
@[expose] public def point (c : ℂ) (k i : ℕ) := critical i c / critical k c

@[expose] public def charge (c : ℂ) (k j i : ℕ) :=
  -FlightResponse.line c k j i * point c k i

@[expose] public def part (c : ℂ) (k j : ℕ) :=
  corrected c k (Ratio.field c j) (velocity c j)

public lemma partial_fractions (s : InfiniteReturns c) (k j : ℕ) (z : ℂ) :
    part c k j z = (∑ l ∈ Finset.range j, charge c k j l / (z-point c k l))+
      (critical k c/critical j c)/z := by
  rw [part,corrected,FlightResponse.identity s,FlightResponse.polesAt]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := congrFun (convert_pair (FlightResponse.line c k j i) 0
    (s.no_center i) (s.no_center k)) z
  simpa only [pair,Pi.zero_apply,zero_mul,zero_div,zero_add,zero_sub,charge,point] using e

public lemma charge_eq (s : InfiniteReturns c) (k j i : ℕ) :
    charge c k j i = critical k c * dyn c j / (critical j c * dyn c i) := by
  have t := s.no_center k
  have p := s.no_center j
  have q := s.no_center i
  have e := s.nonzero i
  rw [charge,point,FlightResponse.line,Ratio.factor,dyn_succ]
  field_simp

public lemma charge_lower (Ω : Source c k r ρ A B δ) (l : i ≤ k)
    (d : ε ≤ ‖dyn c (j+1)‖) (t : 1 ≤ T)
    (x : ‖point c k i‖ ≤ T) (y : ‖point c k j‖ ≤ T) :
    ε/(8*A*T^3) ≤ ‖charge c k j i‖ := by
  have v := norm_pos_iff.mpr (Ω.returns.no_center k)
  have h := norm_pos_iff.mpr (Ω.returns.no_center j)
  have w := norm_pos_iff.mpr (Ω.returns.nonzero i)
  have p := one_pos.trans_le Ω.norm
  have q := one_pos.trans_le t
  rw [point,norm_div,div_le_iff₀ v] at x y
  rw [charge_eq Ω.returns,norm_div,norm_mul,norm_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have g : ‖critical k c‖ * ‖dyn c i‖ ≤ 4*A*T := by
    apply le_of_mul_le_mul_left _ v
    have j : ‖critical k c‖^2*‖dyn c i‖ ≤ 4*A*‖critical i c‖ := by
      rw [Ω.final,← Ω.scale]
      linarith only [mul_le_mul_of_nonneg_left (Ω.clear.slope l) p.le]
    linarith only [j,mul_le_mul_of_nonneg_left x p.le]
  rw [Rescaling.critical_step] at d
  have e : ‖critical j c‖ * ‖dyn c i‖ ≤ T*(4*A*T) := by
    linarith only [mul_le_mul_of_nonneg_right y w.le,mul_le_mul_of_nonneg_left g q.le]
  have b : ε ≤ 2*(T*‖critical k c‖)*‖dyn c j‖ := by
    linarith only [d,mul_le_mul_of_nonneg_right y (norm_nonneg (dyn c j))]
  linarith only [mul_le_mul b e (mul_pos h w).le (by positivity)]

/-- An earlier visit is isolated up to the second visit, at the
scale of the terminal return. -/
@[expose] public def Single (c : ℂ) (k i j : ℕ) (σ : ℝ) :=
  σ ≤ ‖point c k i‖ ∧ ∀ l < j, l ≠ i → σ ≤ dist (point c k l) (point c k i)

private def rest (c : ℂ) (k i j : ℕ) (z : ℂ) :=
  (∑ l ∈ (Finset.range j).erase i, charge c k j l/(z-point c k l))+
    (critical k c/critical j c)/z

private lemma rest_analytic (u : Single c k i j σ) (e : r < σ) (l : n ≤ j) :
    AnalyticOnNhd ℂ (rest c k i n) (closedBall (point c k i) r) := by
  intro z m
  have v := (mem_closedBall.mp m).trans_lt e
  have q : z ≠ 0 := fun w ↦ by
    rw [w,dist_zero_left] at v
    exact v.not_ge u.1
  apply AnalyticAt.add _ (analyticAt_const.div analyticAt_id q)
  apply Finset.analyticAt_fun_sum
  intro y k₀
  obtain ⟨d,t⟩ := Finset.mem_erase.mp k₀
  have P := u.2 y ((Finset.mem_range.mp t).trans_le l) d
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr fun h ↦ v.not_ge (h.symm ▸ P))

public theorem detect_local (s : InfiniteReturns c) (w : i < j) (u : Single c k i j σ)
    (p : 0 < r) (e : r < σ) (g : AnalyticOnNhd ℂ G (closedBall (point c k i) r))
    (V : ∀ z ∈ sphere (point c k i) r, ‖part c k i z-part c k j z-G z‖ ≤ A) :
    ‖charge c k j i‖ ≤ r*A := by
  let x := point c k i
  let H := fun z ↦ rest c k i i z - rest c k i j z - G z
  let F := fun z ↦ (z-x)*H z - charge c k j i
  have H₀ : AnalyticOnNhd ℂ H (closedBall x r) := fun z m ↦
    ((rest_analytic u e w.le z m).sub (rest_analytic u e le_rfl z m)).sub (g _ m)
  have F₀ : AnalyticOnNhd ℂ F (closedBall x r) := fun z m ↦
    ((analyticAt_id.sub analyticAt_const).mul (H₀ z m)).sub analyticAt_const
  have W : ‖F x‖ ≤ r*A := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (F₀.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_
      (subset_closure (mem_ball_self p))
    rw [frontier_ball _ p.ne']
    intro z m
    have f := mem_sphere.mp m
    rw [dist_eq_norm] at f
    have k₀ : z-x ≠ 0 := norm_pos_iff.mp (f.symm ▸ p)
    have R : rest c k i i z = part c k i z := by
      rw [partial_fractions s,rest,Finset.erase_eq_of_notMem (by simp)]
    have P : part c k j z = rest c k i j z + charge c k j i/(z-x) := by
      rw [partial_fractions s,rest,add_right_comm,Finset.sum_erase_add _ _ (Finset.mem_range.mpr w)]
    have U : F z = (z-x)*(part c k i z-part c k j z-G z) := by
      unfold F H
      rw [R,P]
      field_simp
      ring
    rw [U,norm_mul,f]
    exact mul_le_mul_of_nonneg_left (V z m) p.le
  simpa [F] using W

public theorem detect (s : InfiniteReturns c) (w : i < j) (u : Single c k i j σ)
    (p : 0 < r) (e : r < σ) (g : AnalyticOnNhd ℂ G univ)
    (V : ∀ z ∈ sphere (point c k i) r, ‖part c k i z-part c k j z-G z‖ ≤ A) :
    ‖charge c k j i‖ ≤ r*A :=
  detect_local s w u p e (g.mono (subset_univ _)) V

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
