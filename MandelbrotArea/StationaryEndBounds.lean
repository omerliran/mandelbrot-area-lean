module

public import MandelbrotArea.StationaryKernel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform comparison at both ends of a periodic differential

Use the exponential coordinate at the upper end and its reciprocal at
the lower end. In either coordinate the model is analytic at zero and
has a numerator nonzero at one. Factoring the order of vanishing at
zero gives comparison even when the differential tends to zero.
-/

open Set Filter Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- At comparable scales, a nonzero analytic germ has comparable norms.
The constant accounts for its finite order at the origin. -/
private lemma germ_bound {f : ℂ → ℂ} (a : AnalyticAt ℂ f 0)
    (nz : ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = 0) {L : ℝ} (l : 1 ≤ L) :
    ∃ δ K M : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < M ∧
      ∀ t : ℂ, ‖t‖ < δ → t ≠ 0 → f t ≠ 0 ∧ ‖f t‖ ≤ M ∧
        ∀ s : ℂ, ‖s‖ < δ → ‖t‖ ≤ L * ‖s‖ → ‖f t‖ ≤ K * ‖f s‖ := by
  obtain ⟨n,g,ag,ng,eq⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nz
  simp only [sub_zero,smul_eq_mul] at eq
  have p := norm_pos_iff.mpr ng
  have c := ag.continuousAt.norm
  have good : ∀ᶠ z in 𝓝 (0:ℂ),
      f z = z^n * g z ∧ ‖g 0‖/2 < ‖g z‖ ∧ ‖g z‖ < 2*‖g 0‖ ∧ ‖z‖ < 1 :=
    eq.and ((c.eventually (lt_mem_nhds (half_lt_self p))).and
      ((c.eventually (gt_mem_nhds (by linarith only [p] : ‖g 0‖ < 2*‖g 0‖))).and
        ((show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball 0 1 from ball_mem_nhds _ one_pos).mono
          fun _ h ↦ mem_ball_zero_iff.mp h)))
  obtain ⟨δ,dp,h⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨δ,4 * L^n,2*‖g 0‖,dp,by linarith only [one_le_pow₀ l (n := n)],by positivity,?_⟩
  intro t ht nt
  obtain ⟨et,lt,ut,small⟩ := h (mem_ball_zero_iff.mpr ht)
  rw [et,norm_mul,norm_pow]
  refine ⟨mul_ne_zero (pow_ne_zero _ nt) (norm_pos_iff.mp ((half_pos p).trans lt)),?_,?_⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small.le)).trans ut.le
  intro s hs comp
  obtain ⟨es,ls,_⟩ := h (mem_ball_zero_iff.mpr hs)
  rw [es,norm_mul,norm_pow]
  have ratio : ‖g t‖ ≤ 4*‖g s‖ := by linarith only [ut,ls]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) comp n) ratio (norm_nonneg _)
    (pow_nonneg ((norm_nonneg _).trans comp) _)).trans_eq ?_
  rw [mul_pow]
  ring

private def endFunction (d B C : ℂ) (N : ℂ → ℂ) (w : ℂ) :=
  d * (N w / (w-1))^2 + B * (N w / (w-1)) + C

private lemma nonzero_germ {d : ℂ} (dn : d ≠ 0) (B C : ℂ)
    {N : ℂ → ℂ} (a : AnalyticOnNhd ℂ N univ) (n : N 1 ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 (0:ℂ), endFunction d B C N w = 0 := by
  let P := fun w ↦ d * (N w)^2 + B * N w * (w-1) + C * (w-1)^2
  have ap : AnalyticOnNhd ℂ P univ := fun w hw ↦
    ((analyticAt_const.mul ((a w hw).pow 2)).add
      ((analyticAt_const.mul (a w hw)).mul (analyticAt_id.sub analyticAt_const))).add
        (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))
  intro h
  have flat : P =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0 := by
    filter_upwards [h,eventually_ne_nhds (zero_ne_one : (0:ℂ) ≠ 1)] with w e ne
    have nz := sub_ne_zero.mpr ne
    calc
      P w = (w-1)^2 * endFunction d B C N w := by
        unfold P endFunction
        field_simp
      _ = 0 := by rw [e,mul_zero]
  have e := congrFun (ap.eq_of_eventuallyEq analyticOnNhd_const flat) 1
  simp only [P,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at e
  exact mul_ne_zero dn (pow_ne_zero _ n) e

private lemma upper_bound {d B C : ℂ} {N q : ℂ → ℂ} (dn : d ≠ 0)
    (a : AnalyticOnNhd ℂ N univ) (n : N 1 ≠ 0)
    (rep : ∀ z : ℂ, 0 < z.im → q z = endFunction d B C N (Complex.exp (z*periodL))) :
    ∃ R K M : ℝ, 4 ≤ R ∧ 1 ≤ K ∧ 0 < M ∧ ∀ x : ℂ, R ≤ x.im →
      q x ≠ 0 ∧ ‖q x‖ ≤ M ∧ ∀ y ∈ closedBall x 4, ‖q x‖ ≤ K * ‖q y‖ := by
  have ratio : AnalyticAt ℂ (fun w ↦ N w / (w-1)) 0 :=
    (a 0 (mem_univ _)).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr zero_ne_one)
  have an : AnalyticAt ℂ (endFunction d B C N) 0 :=
    ((analyticAt_const.mul (ratio.pow 2)).add (analyticAt_const.mul ratio)).add analyticAt_const
  have pp : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  obtain ⟨δ,K,M,dp,kp,mp,b⟩ := germ_bound an (nonzero_germ dn B C a n)
    (Real.one_le_exp (show 0 ≤ 4*(2*π) by positivity))
  have small (z : ℂ) (hz : 1 + |Real.log δ| ≤ z.im) :
      ‖Complex.exp (z*periodL)‖ < δ := by
    rw [period_exp_norm]
    apply lt_of_lt_of_eq _ (Real.exp_log dp)
    rw [Real.exp_lt_exp]
    have p : 0 ≤ z.im := by linarith only [hz,abs_nonneg (Real.log δ)]
    linarith only [hz,neg_le_abs (Real.log δ),le_mul_of_one_le_right p pp]
  refine ⟨5+|Real.log δ|,K,M,by linarith only [abs_nonneg (Real.log δ)],kp,mp,?_⟩
  intro x hx
  obtain ⟨nz,size,comp⟩ := b _ (small x (by linarith only [hx])) (Complex.exp_ne_zero _)
  rw [rep x (by linarith only [hx,abs_nonneg (Real.log δ)])]
  refine ⟨nz,size,?_⟩
  intro y hy
  have m := Complex.abs_im_le_norm (y-x)
  rw [Complex.sub_im,← dist_eq_norm] at m
  obtain ⟨lo,hi⟩ := abs_le.mp (m.trans (mem_closedBall.mp hy))
  rw [rep y (by linarith only [hx,lo,abs_nonneg (Real.log δ)])]
  apply comp _ (small y (by linarith only [hx,lo]))
  rw [period_exp_norm,period_exp_norm,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hi (zero_le_one.trans pp)]

private lemma reflected_kernel (z : ℂ) :
    periodKernel (-z) = -periodL * Complex.exp (z*periodL) / (Complex.exp (z*periodL)-1) := by
  rw [periodKernel,neg_mul,Complex.exp_neg,← one_div,div_sub_one (Complex.exp_ne_zero _),
    div_div_eq_mul_div,← neg_sub,div_neg_eq_neg_div,← neg_div,← neg_mul]

/-- On both ends the periodic model has no zeros, is bounded above,
and has uniformly comparable norms on disks of radius four. -/
public theorem periodic_end_bounds {q : ℂ → ℂ} {d B C : ℂ} (dn : d ≠ 0)
    (model : ∀ z ∈ (range (fun m : ℤ ↦ (m:ℂ)))ᶜ,
      q z = d * periodKernel z ^ 2 + B * periodKernel z + C) :
    ∃ R K M : ℝ, 4 ≤ R ∧ 1 ≤ K ∧ 0 < M ∧ ∀ x : ℂ, R ≤ |x.im| →
      q x ≠ 0 ∧ ‖q x‖ ≤ M ∧ ∀ y ∈ closedBall x 4, ‖q x‖ ≤ K * ‖q y‖ := by
  obtain ⟨R,K,M,rp,kp,mp,upper⟩ := upper_bound (B := B) (C := C) (q := q)
    (N := fun _ ↦ periodL) dn analyticOnNhd_const periodL_ne (by
      intro z hz
      exact model z (by rintro ⟨m,rfl⟩; simp at hz))
  obtain ⟨S,L,P,_,_,_,lower⟩ := upper_bound (B := B) (C := C) (q := fun z ↦ q (-z))
    (N := fun w ↦ -periodL*w) dn (fun _ _ ↦ analyticAt_const.mul analyticAt_id)
    (by rw [mul_one]; exact neg_ne_zero.mpr periodL_ne) (by
      intro z hz
      have off : -z ∉ range (fun m : ℤ ↦ (m:ℂ)) := by
        rintro ⟨m,h⟩
        have e := congrArg Complex.im h
        simp only [Complex.intCast_im,Complex.neg_im] at e
        linarith only [e,hz]
      rw [model _ off,reflected_kernel]
      rfl)
  refine ⟨max R S,max K L,max M P,rp.trans (le_max_left _ _),kp.trans (le_max_left _ _),
    mp.trans_le (le_max_left _ _),?_⟩
  intro x hx
  rcases le_abs.mp hx with h|h
  · obtain ⟨nz,sz,comp⟩ := upper x ((le_max_left _ _).trans h)
    exact ⟨nz,sz.trans (le_max_left _ _),fun y hy ↦ (comp y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · have e := lower (-x) (by rw [Complex.neg_im]; linarith only [h,le_max_right R S])
    rw [neg_neg] at e
    refine ⟨e.1,e.2.1.trans (le_max_right _ _),?_⟩
    intro y hy
    have l := e.2.2 (-y) (by rwa [mem_closedBall,dist_neg_neg,← mem_closedBall])
    rw [neg_neg] at l
    exact l.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end
end MandelbrotArea.Periods.Stationary
