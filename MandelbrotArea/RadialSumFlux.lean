module

public import MandelbrotArea.RadialSumGrid
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Green's boundary form on a finite root grid
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Lauricella

public lemma expand (e : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : ‖z‖ < r) :
    HasSum (fun i ↦ taylor f i * z^i) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball
    (e.differentiableOn.mono ball_subset_closedBall) (mem_ball_zero_iff.mpr h)).congr_fun ?_
  intro i
  simp only [taylor,sub_zero,smul_eq_mul,div_eq_mul_inv]
  ring

public lemma expand_velocity (e : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : ‖z‖ < r) :
    HasSum (fun i : ℕ ↦ ((π:ℂ)*i*taylor f i) * z^i) ((π:ℂ)*z*deriv f z) := by
  have g : AnalyticOnNhd ℂ (deriv f) (closedBall 0 r) :=
    fun w hw ↦ (e w hw).deriv
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
  refine ((expand g h).mul_left ((π:ℂ)*z)).congr_fun ?_
  intro i
  rw [taylor,taylor,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  have a : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have b : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  field_simp

@[expose] public def flux (f : ℂ → ℂ) (z : ℂ) :=
  (π:ℂ)*z*deriv f z * conj (f z)

@[expose] public def pair (f : ℂ → ℂ) (ij : ℕ × ℕ) :=
  (π:ℂ)*ij.1*taylor f ij.1 * conj (taylor f ij.2)

public lemma pair_modes (e : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : ‖z‖ < r) :
    HasSum (fun ij : ℕ × ℕ ↦ mode ij.1 ij.2 (pair f ij) z) (flux f z) := by
  have a := expand_velocity e h
  have b := Complex.hasSum_conj'.mpr (expand e h)
  refine (a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)).congr_fun ?_
  intro ij
  simp only [mode,pair,map_mul]
  ring

public lemma pair_weight (e : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : 0 ≤ s) (l : s < r) :
    Summable (fun ij : ℕ × ℕ ↦ ‖pair f ij‖ * s^(ij.1+ij.2)) := by
  have y := (pair_modes e (z:=(s:ℂ)) (by rwa [Complex.norm_real,Real.norm_of_nonneg h])).summable.norm
  simpa only [mode,norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg h,
    pow_add,mul_assoc] using y

public lemma averaged_modes (e : AnalyticOnNhd ℂ f (closedBall 0 r)) (h : 1 < r)
    (p : 0 < q) :
    HasSum (fun ij : ℕ × ℕ ↦ average q (mode ij.1 ij.2 (pair f ij)))
      (average q (flux f)) := by
  exact (hasSum_sum (s:=Finset.range q) (f:=fun k ij ↦
      mode ij.1 ij.2 (pair f ij) (rotor q ^ k)) (a:=fun k ↦ flux f (rotor q ^ k))
      fun k _ ↦ pair_modes e ((unit p k).trans_lt h)).div_const _

public lemma diagonal_total (U : ↑components) :
    HasSum (fun ij : ℕ × ℕ ↦ if ij.1 = ij.2 then pair (extended U) ij else 0)
      (volume.real U.val : ℂ) := by
  have e := Collar.spec U
  have w := pair_weight e.analytic (s:=1) zero_le_one (lt_add_of_pos_right _ e.pos)
  simp only [one_pow,mul_one] at w
  have t : Summable (fun ij : ℕ × ℕ ↦ if ij.1 = ij.2 then pair (extended U) ij else 0) := by
    apply Summable.of_norm_bounded w
    intro ij
    split <;> simp
  have d : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (restrict U hz).symm)
  have v := Complex.hasSum_ofReal.mpr (Collar.area_sum U)
  have i : ∀ n, HasSum
      (fun j ↦ if n = j then pair (extended U) (n,j) else 0)
      (centerTerm (central U) n:ℂ) := by
    intro n
    refine (hasSum_ite_eq' n (centerTerm (central U) n:ℂ)).congr_fun ?_
    intro j
    by_cases h : n = j
    · subst j
      simp only [ite_true,pair]
      rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        centerTerm,coefficient,d.iteratedDeriv_eq n,taylor]
      push_cast
      rfl
    · simp [h]
  exact t.hasSum_iff.mpr ((t.hasSum.prod_fiberwise i).unique v)

@[expose] public def budget (f : ℂ → ℂ) (s : ℝ) :=
  2 * ∑' ij : ℕ × ℕ, ‖pair f ij‖ * s^(ij.1+ij.2)

public theorem geometric (e : Collar U r) (h : 1 ≤ s) (l : s < 1 + r) (p : 0 < q) :
    ‖average q (flux (extended U)) - (volume.real U.val:ℂ)‖ * s^q ≤
      budget (extended U) s := by
  have y := averaged_modes e.analytic (lt_add_of_pos_right _ e.pos) p
  have b := ((pair_weight e.analytic (zero_le_one.trans h) l).hasSum).mul_left 2
  have t := ((y.sub (diagonal_total U)).mul_right ((s:ℂ)^q)).norm_le_of_bounded b
    (by
      intro ij
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h)]
      exact average_error p h _ _ _)
  rwa [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h)] at t

public theorem boundary_limit (U : ↑components) :
    Tendsto (fun q ↦ average q (flux (extended U))) atTop (𝓝 (volume.real U.val:ℂ)) := by
  obtain ⟨r,e⟩ := Collar.exists_width U
  obtain ⟨s,h,l⟩ := exists_between (lt_add_of_pos_right _ e.pos)
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr (zero_lt_one.trans h)).le (inv_lt_one_of_one_lt₀ h)).const_mul
    (budget (extended U) s)
  rw [mul_zero] at v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ v
  filter_upwards [eventually_gt_atTop 0] with q p
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos (zero_lt_one.trans h) _)]
  exact geometric e h.le l p

end
end MandelbrotArea.Periods.RadialSum
