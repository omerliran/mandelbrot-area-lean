module

public import MandelbrotArea.PerturbBackward
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Critical orbit confinement, attraction and injectivity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma inside_factor (h : AnalyticAt ℂ f x) (e : f x = x)
    (d : ‖deriv f x‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ z in 𝓝 x, ‖f z-x‖ ≤ r*‖z-x‖ := by
  obtain ⟨r,v,u⟩ := exists_between d
  have b : ‖dslope f x x‖ < r := by rwa [dslope_same]
  refine ⟨r,(norm_nonneg _).trans_lt v,u,?_⟩
  filter_upwards [h.dslope.continuousAt.norm.eventually_lt continuousAt_const b] with z hz
  have g := sub_smul_dslope f x z
  rw [e,smul_eq_mul] at g
  rw [← g,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

namespace Inside
variable (h : Inside F k a x)
include h

public lemma inject (p : mult F k a x ≠ 0) : Injective (track F a) := by
  suffices ∀ i j : ℕ, i < j → track F a i ≠ track F a j by
    exact fun i j v ↦ (lt_trichotomy i j).elim (fun l ↦ (this i j l v).elim)
      (fun b ↦ b.resolve_right (fun l ↦ this j i l v.symm))
  intro i j l d
  have t (n) : track F a n ∈ track F a '' Iio j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases v : n < j
      · exact ⟨n,v,rfl⟩
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt v)
      have e : track F a (j+m) = track F a (i+m) := by
        rw [track,track,add_comm j m,add_comm i m,iterate_add_apply,iterate_add_apply,
          show (act F a)^[j] 0 = (act F a)^[i] 0 from d.symm]
      rw [e]
      exact ih _ (by omega)
  let S := (track F a '' Iio j) \ {x}
  have c : IsClosed S := (((finite_Iio j).image _).sdiff).isClosed
  have y : x ∈ Sᶜ := fun z ↦ z.2 rfl
  obtain ⟨r,b,o⟩ := Metric.mem_nhds_iff.mp (c.isOpen_compl.mem_nhds y)
  obtain ⟨n,_,v,w⟩ := h.approach (lt_min b zero_lt_one) (min_le_right _ _)
  exact o (ball_subset_ball (min_le_left _ _) v) ⟨t n,fun z ↦ p (w z)⟩

public lemma trap :
    ∃ R r : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < r ∧ r < 1 ∧
      ∀ z ∈ ball x R, ‖(act F a)^[k] z - x‖ ≤ r*‖z-x‖ ∧
        ∀ i < k, ‖(act F a)^[i] z‖ < 5 := by
  obtain ⟨r,o,d,j⟩ := inside_factor (h.slice k) h.fixed h.attracting
  have e : ∀ᶠ z in 𝓝 x, ∀ i ∈ Iio k, ‖(act F a)^[i] z‖ < 5 := by
    apply (eventually_all_finite (finite_Iio k)).mpr
    intro i _
    exact (h.slice i).continuousAt.norm.eventually_lt continuousAt_const
      (lt_trans (h.shift i).tight (by norm_num))
  obtain ⟨R,p,g⟩ := Metric.eventually_nhds_iff_ball.mp (j.and e)
  exact ⟨min R 1,r,lt_min p zero_lt_one,min_le_right _ _,o,d,fun _ hz ↦
    g _ (ball_subset_ball (min_le_left _ _) hz)⟩

public theorem capture :
    Confined F a 0 ∧ ∃ N, Tendsto (fun m ↦ track F a (k*m+N)) atTop (𝓝 x) := by
  obtain ⟨R,r,t,v,p,q,l⟩ := h.trap
  obtain ⟨N,b,m,_⟩ := h.approach t v
  let X := fun n ↦ track F a (k*n+N)
  have s (n) : X (n+1) = (act F a)^[k] (X n) := by
    dsimp only [X,track]
    rw [Nat.mul_succ,add_comm (k*n),add_assoc,iterate_add_apply]
  have u (n) : ‖X n - x‖ ≤ r^n * ‖track F a N-x‖ ∧ X n ∈ ball x R := by
    induction n with
    | zero => simpa [X] using m
    | succ n ih =>
      have y : ‖X (n+1)-x‖ ≤ r*‖X n-x‖ := by rw [s];exact (l _ ih.2).1
      refine ⟨y.trans (by rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 p.le),
        mem_ball.mpr ?_⟩
      rw [dist_eq_norm]
      exact (y.trans (mul_le_of_le_one_left (norm_nonneg _) q.le)).trans_lt
        (by rw [← dist_eq_norm];exact mem_ball.mp ih.2)
  refine ⟨⟨h.small,h.param,?_⟩,N,?_⟩
  · intro i
    rcases le_total i N with y|y
    · exact b _ y
    have e : track F a i = (act F a)^[(i-N)%k] (X ((i-N)/k)) := by
      unfold X track
      rw [← iterate_add_apply,← add_assoc,Nat.mod_add_div,Nat.sub_add_cancel y]
    change ‖track F a i‖ ≤ 5
    rw [e]
    exact ((l _ (u _).2).2 _ (Nat.mod_lt _ h.pos)).le
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have d := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le q).mul_const ‖track F a N-x‖
    rw [zero_mul] at d
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (u n).1) d

end Inside

end
end MandelbrotArea.Periods.Perturbation
