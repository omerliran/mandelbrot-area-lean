module

public import MandelbrotArea.UniformEscape
public import MandelbrotArea.CenterInradius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform approximation of the entire boundary

Neither the short return nor its multiple has to be fixed. A single
length threshold suffices at all boundary points.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

public lemma target_near (h : a ∈ frontier M) (p : 0 < r) :
    ∃ L : ℕ, ∀ n k : ℕ, L ≤ (n+1)*(k+2) → ∃ c ∈ ball a r, Target n k c := by
  have t : a ∈ closure Mᶜ := by rw [closure_compl]; exact h.2
  obtain ⟨z,e,d⟩ := Metric.mem_closure_iff.mp t _ (Rigidity.safe_pos p)
  obtain ⟨L,u⟩ := eventually_atTop.mp (escape_dominates e)
  refine ⟨L+1,fun n k y ↦ ?_⟩
  by_contra! f
  have w := free_bound (frontier_subset h) p f (mem_ball.mpr ((dist_comm z a).trans_lt d))
  have q : 2*n+2 ≤ (n+1)*(k+2) := by nlinarith
  have g := u ((n+1)*(k+2)-1) (by omega) n (by omega)
  rw [← zero_start z ((n+1)*(k+2)-1),Nat.sub_add_cancel (by omega)] at g
  exact g.not_ge w

public theorem uniform (p : 0 < r) :
    ∃ L : ℕ, ∀ n k : ℕ, L ≤ (n+1)*(k+2) → ∀ z ∈ frontier M,
      ∃ c ∈ ball z r, Target n k c := by
  have cp : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  obtain ⟨s,b⟩ := (cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset).elim_finite_subcover
    (fun z : ↑(frontier M) ↦ ball z.val (r/2)) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos p)⟩)
  choose L y using fun z : ↑(frontier M) ↦ target_near z.property (half_pos p)
  refine ⟨s.sup L,fun n k l z hz ↦ ?_⟩
  obtain ⟨x,hx,d⟩ := mem_iUnion₂.mp (b hz)
  obtain ⟨c,m,f⟩ := y x n k ((Finset.le_sup hx).trans l)
  refine ⟨c,mem_ball.mpr ?_,f⟩
  linarith [dist_triangle_right c z x.val,mem_ball.mp m,mem_ball.mp d]

public theorem uniform_radius (p : 0 < r) :
    ∃ L : ℕ, ∀ b : ↑centers, ∀ k : ℕ, L ≤ (index b+1)*(k+2) →
      inradius b ≤ radius b k ∧ radius b k < inradius b + r := by
  obtain ⟨L,l⟩ := uniform p
  refine ⟨L,fun b k h ↦ ⟨inradius_le b k,?_⟩⟩
  obtain ⟨z,m,t⟩ := nearest b
  obtain ⟨x,e,f⟩ := l _ _ h z m
  rw [t]
  exact (radius_le b f).trans_lt (by linarith [mem_ball.mp e,dist_triangle_right x b.val z])

public theorem radius_limit (b : ↑centers) :
    Tendsto (radius b) atTop (𝓝 (infDist b.val Mᶜ)) := by
  rw [Metric.tendsto_atTop]
  intro ε p
  obtain ⟨L,l⟩ := uniform_radius p
  refine ⟨L,fun k hk ↦ ?_⟩
  have g := l b k (by nlinarith)
  rw [Real.dist_eq,← inradius,abs_of_nonneg (sub_nonneg.mpr g.1)]
  linarith [g.2]

end
end MandelbrotArea.Periods.ReturnRatio
