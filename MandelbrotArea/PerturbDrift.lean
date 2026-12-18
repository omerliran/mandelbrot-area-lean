module

public import MandelbrotArea.PerturbTangent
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
# Adding a small entire vector field after each lift
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

@[expose] public def Fine (S : Set ℂ) (V : ℂ → ℂ) (ε : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, ‖V x-V y‖ ≤ ε * ‖x-y‖

public lemma Fine.scale (q : Fine S V ε) (p : ‖c‖ * ε ≤ δ) : Fine S (c • V) δ := by
  intro x hx y hy
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (q x hx y hy) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right p (norm_nonneg _)

public lemma Fine.avoid (q : Fine S V (1/2)) (p : w ∈ ball (0:ℂ) 1) :
    InjOn (fun x ↦ x+w*V x) S := by
  intro x hx y hy e
  have l : x-y = w*(V y-V x) := by dsimp only at e; linear_combination e
  have d := congrArg norm l
  rw [norm_mul] at d
  have t := mul_le_of_le_one_left (norm_nonneg (V y - V x)) (mem_ball_zero_iff.mp p).le
  have k := q y hy x hx
  rw [norm_sub_rev y x] at k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [d,t,k]))

public lemma Fine.size (q : Fine S V (1/2)) (z : 0 ∈ S) (b : V 0 = 0)
    (l : x ∈ S) (h : ‖x‖ ≤ 5) (p : w ∈ ball (0:ℂ) 1) : ‖x+w*V x‖ ≤ 8 := by
  have d := q x l 0 z
  rw [b,sub_zero,sub_zero] at d
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith only [d,h,mul_le_of_le_one_left (norm_nonneg (V x)) (mem_ball_zero_iff.mp p).le]

public lemma Post.start (p : Post F a S) (q : Fine S V (1/2)) (b : V 0 = 0) :
    ∃ Z, Motion S Z 8 ∧ dot Z = V := by
  refine ⟨fun x w ↦ x + w*V x,⟨fun x _ ↦ by simp,fun _ _ ↦ by simp [b],
    fun _ _ _ _ ↦ analyticAt_const.add (analyticAt_id.mul analyticAt_const),
    fun x hx w hw ↦ q.size p.zero b hx (p.bound x hx) hw,
    fun w hw ↦ q.avoid hw⟩,?_⟩
  funext x
  simpa only [dot,one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const (V x)).const_add x).deriv

public lemma drift_size (h : AnalyticOnNhd ℂ P univ) :
    ∃ c : ℂ, c ≠ 0 ∧ Fine (closedBall 0 5) (c • P) (1/2) := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 16).exists_bound_of_continuousOn
    (h.continuousOn.mono (subset_univ _))
  have t : 0 ≤ B := (norm_nonneg _).trans (b 0 (by simp))
  have f : Fine (closedBall 0 5) P (2*B/11) := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have m : MapsTo P (ball y 11) (closedBall (P y) (2*B)) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      have j : ‖z‖ ≤ 16 := by
        rw [mem_ball,dist_eq_norm] at hz
        linarith only [hz,hy,norm_sub_norm_le z y]
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (b _ (mem_closedBall_zero_iff.mpr j))
        (b _ (mem_closedBall_zero_iff.mpr (hy.trans (by norm_num)))))
    have k : x ∈ ball y 11 := by
      rw [mem_ball,dist_eq_norm]; linarith only [norm_sub_le x y,hx,hy]
    rw [← dist_eq_norm,← dist_eq_norm]
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (h.differentiableOn.mono (subset_univ _)) m k
  refine ⟨((B+1:ℝ):ℂ)⁻¹,by exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
    f.scale ?_⟩
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < B+1),
    inv_mul_le_iff₀ (by positivity)]
  linarith

public lemma Motion.drift (l : Motion S Y 5) (h : AnalyticOnNhd ℂ P univ)
    (k : Fine (closedBall 0 5) P (1/2)) (b : P 0 = 0) :
    ∃ Z, Motion S Z 8 ∧ EqOn (dot Z) (dot Y + P) S := by
  let Z := fun x w ↦ Y x w + w*P (Y x w)
  have j (x) (hx : x ∈ S) (w) (hw : w ∈ ball (0:ℂ) 1) : Y x w ∈ closedBall (0:ℂ) 5 :=
    mem_closedBall_zero_iff.mpr (l.bound _ hx w hw)
  refine ⟨Z,⟨fun x hx ↦ by simp [Z,l.base _ hx],fun w hw ↦ by simp [Z,l.zero _ hw,b],
    ?_,fun x hx w hw ↦ k.size (by simp) b (j _ hx w hw) (l.bound _ hx w hw) hw,?_⟩,?_⟩
  · intro x hx w hw
    have a := l.ana x hx w hw
    exact a.add (analyticAt_id.mul ((h _ (mem_univ _)).comp a))
  · intro w hw x hx y hy eq
    exact l.inj w hw hx hy (k.avoid hw (j _ hx w hw) (j _ hy w hw) eq)
  · intro x hx
    have a := l.ana x hx _ origin
    have d := a.differentiableAt.hasDerivAt.fun_add ((hasDerivAt_id' (0:ℂ)).fun_mul
      ((h _ (mem_univ _)).comp a).differentiableAt.hasDerivAt)
    change deriv (fun w ↦ Y x w + w*(P ∘ Y x) w) 0 = deriv (Y x) 0 + P x
    rw [d.deriv,comp_apply,l.base _ hx,one_mul,zero_mul,add_zero]

end
end MandelbrotArea.Periods.Perturbation
