module

public import MandelbrotArea.RadialSheet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The extremal image and analytic continuation from a segment
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def slitMap (z : ℂ) := ((1+z)/(1-z))^2

public lemma slit_analytic : AnalyticOnNhd ℂ slitMap (ball 0 1) := by
  intro z h
  have d : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at h)
  exact ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) d).pow _

public lemma sqrt_right (h : 0 < q.re + ‖q‖) : ∃ z : ℂ, 0 < z.re ∧ z^2 = q := by
  have n : q ≠ 0 := by rintro rfl; simp at h
  let t := Complex.exp (Complex.log q/2)
  have e : t^2 = q := by
    rw [pow_two,show t = Complex.exp (Complex.log q/2) from rfl,← Complex.exp_add,
      add_halves,Complex.exp_log n]
  have p : t.re ≠ 0 := by
    intro u
    rw [← e,norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,u] at h
    linarith
  rcases lt_or_gt_of_ne p with l | l
  · exact ⟨-t,by simp [l],by rw [neg_sq,e]⟩
  exact ⟨t,l,e⟩

public lemma slit_range (h : 0 < q.re + ‖q‖) : q ∈ slitMap '' ball 0 1 := by
  obtain ⟨w,a,rfl⟩ := sqrt_right h
  have e : w+1 ≠ 0 := by
    intro h
    have v := congrArg Complex.re h
    simp at v
    linarith
  refine ⟨(w-1)/(w+1),mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [norm_div,div_lt_one (norm_pos_iff.mpr e)]
    have k : ‖w-1‖^2 < ‖w+1‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,map_one,map_one,mul_one]
      linarith
    nlinarith [norm_nonneg (w+1)]
  unfold slitMap
  congr 1
  have l : 1-(w-1)/(w+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro p
    have d := (div_eq_iff e).mp p.symm
    rw [one_mul,sub_eq_add_neg] at d
    exact (by norm_num : (-1:ℂ) ≠ 1) (add_left_cancel d)
  rw [div_eq_iff l]
  field_simp
  ring

public lemma real_rigid (h : ‖z‖ = a) (d : ‖z-1‖ ≤ a-1) : z = (a:ℂ) := by
  have r := Complex.re_le_norm z
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [Complex.sq_norm,Complex.normSq_sub,map_one,map_one,mul_one,← Complex.sq_norm,h] at e
  have m : z.re = a := by linarith
  have v := Complex.sq_norm z
  rw [Complex.normSq_apply,m,h] at v
  exact Complex.ext (by simpa using m) (by rw [Complex.ofReal_im]; nlinarith)

public lemma slit_unique (h : AnalyticOnNhd ℂ f (ball 0 1))
    (d : ∀ t : ℝ, 0 < t → t < 1/3 → f t = (stretch t:ℂ)) :
    EqOn f slitMap (ball 0 1) := by
  apply h.eqOn_of_preconnected_of_frequently_eq slit_analytic
    (convex_ball _ _).isPreconnected (mem_ball_self (x:=(0:ℂ)) one_pos)
  have a : Tendsto (fun t : ℝ ↦ (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have v : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 (↑(0:ℝ):ℂ)) :=
        Complex.continuous_ofReal.continuousAt.continuousWithinAt
      rw [Complex.ofReal_zero] at v
      exact v
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  apply a.frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with t e
  rw [d _ e.1 e.2,stretch,slitMap]
  push_cast
  rfl

end
end MandelbrotArea.Univalent
