module

public import MandelbrotArea.RestrictedBranches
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform inverse lifting and uniqueness of the invariant set

All inverse branches on the marked disk take values in the same
bounded source. Schwarz supplies a modulus of continuity independent
of the depth. This proves the isolated-set criterion for a single
quadratic-like restriction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public theorem lifts (s : QuadraticLike f U V) (t : IsClosed X)
    (b : f 0 ∈ X) (l : MapsTo f X X) (p : y ∈ filled f U) (m : y ∉ X) :
    Lifts f (filled f U) y := by
  have j := s.inside (subset_closure (show y ∈ U from p 0))
  obtain ⟨r,a,u⟩ := Metric.isOpen_iff.mp (s.open_target.sdiff t) y ⟨j,m⟩
  obtain ⟨B,k⟩ := s.relatively_compact.exists_bound_of_continuousOn
    (continuous_id (X:=ℂ)).continuousOn
  let g := fun z : ℂ ↦ y+(r:ℂ)*z
  let w := fun z : ℂ ↦ (z-y)/(r:ℂ)
  have d : AnalyticOnNhd ℂ g disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have R : MapsTo g disk (V \ X) := by
    intro z e
    apply u
    rw [mem_ball,dist_eq_norm,show g z-y = (r:ℂ)*z by simp [g],norm_mul,Complex.norm_real,
      Real.norm_of_nonneg a.le]
    exact mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp e)
  have E (z) : g (w z) = z := by
    unfold g w
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr a.ne'),add_sub_cancel]
  have o : Continuous w := (continuous_id.sub continuous_const).div_const _
  have T : Tendsto (fun z ↦ 2*B*‖w z‖) (𝓝 y) (𝓝 0) := by
    have C : Continuous (fun z ↦ 2*B*‖w z‖) := continuous_const.mul o.norm
    simpa [w] using C.tendsto y
  have J : Tendsto w (𝓝 y) (𝓝 0) := by simpa [w] using o.tendsto y
  intro ε e
  filter_upwards [mem_nhdsWithin_of_mem_nhds (J (ball_mem_nhds _ one_pos)),
    mem_nhdsWithin_of_mem_nhds (T.eventually_lt_const e),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y e)] with z Z L q H n x i F
  rcases Nat.eq_zero_or_pos n with rfl|v
  · exact ⟨z,q,rfl,(show x = y from F).symm ▸ H⟩
  obtain ⟨h,A,u',G,j',I⟩ := many_branches s d R i
    (show f^[n] x = g 0 by simp [g,F]) b l
  refine ⟨h (w z),j' _ Z (by rwa [E]),(G _ Z).trans (E z),?_⟩
  have S : MapsTo h (ball 0 1) (closedBall (h 0) (2*B)) := by
    intro w m
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (k _ (subset_closure (I v m)))
      (k _ (subset_closure (I v Charts.center_mem))))
  have Q := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z e ↦ (A _ e).differentiableAt.differentiableWithinAt) S Z
  rw [div_one,dist_zero_right,u'] at Q
  exact Q.trans_lt L

public theorem unique_set (s : QuadraticLike f U V) (t : Continuous f) (o : IsOpenMap f)
    (a : IsClosed A) (u : filled f U ∩ filled f A ⊆ interior A)
    (e : (0:ℂ) ∈ filled f U ∩ filled f A)
    (b : ∀ z ∈ filled f U, f z ∈ filled f A → z ∈ filled f A) :
    filled f U ⊆ filled f A := by
  have p : MapsTo f (filled f U ∩ filled f A) (filled f U ∩ filled f A) :=
    fun _ y ↦ ⟨return_step y.1,return_step y.2⟩
  have d : IsClosed (filled f A) := by
    have j : filled f A = ⋂ n : ℕ, f^[n] ⁻¹' A := by
      ext z
      simp only [filled,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [j]
    exact isClosed_iInter (fun i ↦ a.preimage (t.iterate _))
  exact isolated s.compact (s.connected t o e.1).2 t (fun _ h ↦ return_step h)
    a u ⟨0,e⟩ b (fun _ j r ↦ lifts s (s.compact.isClosed.inter d)
      (p e) p j (fun v ↦ r v.2))

end
end MandelbrotArea.Periods.Renorm.Envelope
