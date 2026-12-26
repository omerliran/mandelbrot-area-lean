module

public import MandelbrotArea.StationarySample
import MandelbrotArea.StationaryCircle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Ray.Analytic.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A primitive obstruction on a marked cycle

Two divided differences remove the double poles. If every path starting
at a mark and ending at another mark sees the same nonzero test value
up to a small relative error, a primitive must strictly increase past
its maximum real part on the finite cycle.
-/

open Set Metric Function

namespace MandelbrotArea.Periods.Stationary.Sample
noncomputable section

/-- Displacement of the return, normalized to have unit derivative at every mark. -/
@[expose] public def V (S : Sample) (z : ℂ) := (S.F z - z) / (S.μ - 1)

public lemma V_entire (S : Sample) : Differentiable ℂ S.V := by
  have d : Differentiable ℂ S.F := fun z ↦
    (Renorm.iterate_entire S.c S.p z (mem_univ _)).differentiableAt
  exact (d.sub differentiable_id).div_const _

public lemma V_mark (S : Sample) (i : ℕ) : S.V (S.X i) = 0 := by
  have fixed : S.F (S.X i) = S.X i :=
    (show IsPeriodicPt (quad S.c) S.p S.z from S.e.1).apply_iterate i
  rw [V,fixed,sub_self,zero_div]

public lemma deriv_V_mark (S : Sample) (i : ℕ) : deriv S.V (S.X i) = 1 := by
  have nz : S.μ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ S.lo.ne' (by rw [← μ,h,norm_one])
  have d : HasDerivAt S.F S.μ (S.X i) := by
    rw [μ,← turn S.e S.pos i]
    exact (state S.c (S.X i) S.p).2
  exact ((d.sub (hasDerivAt_id' _)).div_const _).deriv.trans (div_self nz)

/-- The analytic values of both slopes are used at a mark. -/
@[expose] public def J (S : Sample) (z : ℂ) :=
  ∑ i ∈ Finset.range S.p, (1 + S.b i * (z - S.X i)) *
    dslope S.V (S.X i) z * dslope (deriv S.V) (S.X i) z

public lemma J_entire (S : Sample) : Differentiable ℂ S.J := by
  intro z
  apply AnalyticAt.differentiableAt
  unfold J
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
  exact ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).mul
    (S.V_entire.analyticAt z).dslope).mul (S.V_entire.deriv.analyticAt z).dslope

/-- Away from the marks the divided differences recover the test product. -/
public lemma J_eq (S : Sample) {z : ℂ} (off : ∀ i < S.p, z ≠ S.X i) :
    S.J z = S.Q z * S.V z * (deriv S.V z - 1) := by
  rw [J,Q,differential,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have ne := off i (Finset.mem_range.mp hi)
  have nz := sub_ne_zero.mpr ne
  rw [dslope_of_ne _ ne,dslope_of_ne _ ne,slope_def_field,slope_def_field,
    V_mark,deriv_V_mark,sub_zero,pole]
  field_simp

/-- A uniform nonzero test value on the boundary circles is impossible
when the two endpoints of every path are marks and all starts occur. -/
public theorem test (S : Sample) {A : ℂ} (nz : A ≠ 0) {Y : ℕ → ℂ → ℂ}
    (an : ∀ k < S.p, Differentiable ℂ (Y k))
    (start : ∀ k < S.p, Y k 0 = S.X k)
    (finish : ∀ k < S.p, ∃ j < S.p, Y k 1 = S.X j)
    (b : ∀ k < S.p, ∀ x ∈ sphere (0:ℂ) (3/2),
      ‖deriv (Y k) x * S.J (Y k x) / A - 1‖ ≤ 1/2) : False := by
  obtain ⟨L,dL⟩ := S.J_entire.isExactOn_univ
  obtain ⟨k,mem,top⟩ := (Finset.range S.p).exists_max_image
    (fun i ↦ (L (S.X i) / A).re) ⟨0,Finset.mem_range.mpr S.pos⟩
  have hk := Finset.mem_range.mp mem
  obtain ⟨j,hj,endpt⟩ := finish k hk
  let G := fun x ↦ (L (Y k x) - A*x) / A
  have dG (x) : HasDerivAt G ((S.J (Y k x) * deriv (Y k) x - A*1) / A) x :=
    (((dL _ (mem_univ _)).comp x (an k hk x).hasDerivAt).sub
      ((hasDerivAt_id' x).const_mul A)).div_const A
  have d : Differentiable ℂ G := fun x ↦ (dG x).differentiableAt
  have bound : ∀ x ∈ closedBall (0:ℂ) (3/2), ‖deriv G x‖ ≤ 1/2 := by
    rw [← closure_ball _ (by norm_num : (3:ℝ)/2 ≠ 0)]
    refine fun _ m ↦ Complex.norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball d.deriv.diffContOnCl ?_ m
    rw [frontier_ball _ (by norm_num : (3:ℝ)/2 ≠ 0)]
    intro x hx
    rw [(dG x).deriv,mul_one,sub_div,div_self nz,mul_comm]
    exact b k hk x hx
  have step := (convex_closedBall (0:ℂ) (3/2)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ d x) bound (mem_closedBall_self (by norm_num))
    (show (1:ℂ) ∈ closedBall (0:ℂ) (3/2) by rw [mem_closedBall_zero_iff,norm_one]; norm_num)
  simp only [G,start k hk,endpt,mul_one,mul_zero,sub_zero,sub_div,div_self nz,zero_div,norm_one]
    at step
  have lim := (Complex.abs_re_le_norm _).trans step
  rw [Complex.sub_re,Complex.sub_re,Complex.one_re] at lim
  linarith only [(abs_le.mp lim).1,top j (Finset.mem_range.mpr hj)]

end
end MandelbrotArea.Periods.Stationary.Sample
