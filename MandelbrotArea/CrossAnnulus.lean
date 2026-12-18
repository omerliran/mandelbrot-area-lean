module

public import MandelbrotArea.DirichletGrowth
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary estimates from analytic continuation

Propagate a bound through the unit circle by dividing by a monomial.
Only analyticity and a bound on the outer circle are needed on the
extended side.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Dirichlet

variable {z : ℂ} {r R A : ℝ} {f : ℂ → ℂ} {N : ℕ}

public lemma annulus (p : 0 < r)
    (h : AnalyticOnNhd ℂ f (closedBall 0 R))
    (inner : ∀ u, ‖u‖ = r → ‖f u‖ ≤ A*r^N)
    (outer : ∀ u, ‖u‖ = R → ‖f u‖ ≤ A*R^N) (l : r ≤ ‖z‖) (t : ‖z‖ ≤ R) :
    ‖f z‖ ≤ A*‖z‖^N := by
  let S := {u : ℂ | r ≤ ‖u‖ ∧ ‖u‖ ≤ R}
  have cl : IsClosed S := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have sub : S ⊆ closedBall 0 R := fun _ e ↦ mem_closedBall_zero_iff.mpr e.2
  have b := isBounded_closedBall.subset sub
  let g := fun u ↦ f u/u^N
  have a : AnalyticOnNhd ℂ g S := fun u hu ↦
    (h _ (sub hu)).fun_div (analyticAt_id.pow N)
      (pow_ne_zero _ (norm_pos_iff.mp (p.trans_le hu.1)))
  have d : DiffContOnCl ℂ g S :=
    ⟨a.differentiableOn,cl.closure_eq.symm ▸ a.continuousOn⟩
  have m (u : ℂ) (h : u ∈ S) : ‖g u‖ ≤ A ↔ ‖f u‖ ≤ A*‖u‖^N := by
    rw [show g u = f u/u^N from rfl,norm_div,norm_pow,div_le_iff₀ (pow_pos (p.trans_le h.1) _)]
  have k (u : ℂ) (e : u ∈ frontier S) : ‖g u‖ ≤ A := by
    have s : u ∈ S := cl.closure_eq ▸ (show u ∈ closure S from frontier_subset_closure e)
    rw [m u s]
    rcases s.1.eq_or_lt with y|y
    · rw [← y]; exact inner _ y.symm
    rcases s.2.eq_or_lt with w|w
    · rw [w]; exact outer _ w
    exact (e.2 (mem_interior_iff_mem_nhds.mpr
      (continuous_norm.continuousAt.eventually (Ioo_mem_nhds y w) |>.mono
        (fun _ v ↦ ⟨v.1.le,v.2.le⟩)))).elim
  have v : z ∈ S := ⟨l,t⟩
  exact (m z v).mp (Complex.norm_le_of_forall_mem_frontier_norm_le b d k (subset_closure v))

public lemma radii (n : 0 < N) :
    0 < 1-1/(2*(N:ℝ)) ∧ 1/2 ≤ (1-1/(2*(N:ℝ)))^N ∧
    (1+1/(2*(N:ℝ)))^N ≤ 2 ∧ 1+1/(2*(N:ℝ)) ≤ 2 := by
  have u : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have b : 1/(2*(N:ℝ)) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p : 0 < 1-1/(2*(N:ℝ)) := by linarith
  have m : 1/2 ≤ (1-1/(2*(N:ℝ)))^N := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) N)
    field_simp
    linarith
  refine ⟨p,m,?_,by linarith⟩
  have v : (1-1/(2*(N:ℝ)))*(1+1/(2*(N:ℝ))) ≤ 1 := by nlinarith [sq_nonneg (1/(2*(N:ℝ)))]
  have w := pow_le_one₀ (mul_nonneg p.le (by positivity)) v (n:=N)
  rw [mul_pow] at w
  linarith [mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (1+1/(2*(N:ℝ)))^N)]

public theorem propagate (n : 0 < N) (s : 0 ≤ A)
    (h : AnalyticOnNhd ℂ f (closedBall 0 2))
    (inner : ∀ u, ‖u‖ ≤ 1-1/(2*(N:ℝ)) → ‖f u‖ ≤ A)
    (outer : ∀ u, ‖u‖ = 2 → ‖f u‖ ≤ A*2^N)
    (l : ‖z‖ ≤ 1+1/(2*(N:ℝ))) : ‖f z‖ ≤ 4*A := by
  obtain ⟨p,b,d,t⟩ := radii n
  rcases le_total ‖z‖ (1-1/(2*(N:ℝ))) with u|u
  · linarith [inner _ u]
  have m := annulus (A:=2*A) (N:=N) p h
    (fun v hv ↦ by linarith [inner v hv.le,mul_le_mul_of_nonneg_left b s])
    (fun v hv ↦ by linarith [outer v hv,norm_nonneg (f v)]) u (l.trans t)
  have w := (pow_le_pow_left₀ (norm_nonneg z) l N).trans d
  linarith [mul_le_mul_of_nonneg_left w s]

end Dirichlet

end
end MandelbrotArea.Periods
