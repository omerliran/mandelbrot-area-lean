module

public import MandelbrotArea.DirichletMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# No analytic continuation through a divergent boundary moment

Along real arguments approaching one from the right, an appropriate
derivative is unbounded. This excludes even local continuation there.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid MvPolynomial

variable {ι : Type} {q : MvPolynomial ι ℤ}

open LSeries

namespace OnLattice

variable (h : OnLattice q)
include h

public lemma inside {s : ℂ} (l : 1 < s.re) :
    abscissaOfAbsConv (reps q) < s.re :=
  lt_of_le_of_lt h.abscissa_le (by exact_mod_cast l)

public theorem signed {x : ℝ} (l : 1 < x) (k : ℕ) :
    HasSum (cost q k x) (((-1:ℂ)^k * iteratedDeriv k (Z q) (x:ℂ)).re) := by
  have u : Z q =ᶠ[𝓝 (x:ℂ)] LSeries (reps q) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (x:ℂ).re from l))] with s hs
    exact h.lseries (le_of_lt hs)
  rw [u.iteratedDeriv_eq k,LSeries_iteratedDeriv _ (h.inside l),← mul_assoc,
    ← pow_add,Even.neg_one_pow ⟨k,rfl⟩,one_mul]
  have t : LSeriesSummable (logMul^[k] (reps q)) x :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rw [abscissaOfAbsConv_logPowMul]; exact h.inside l)
  refine ((Complex.hasSum_iff _ _).mp t.hasSum).1.congr_fun fun n ↦ ?_
  rw [cost_eq _ _ (zero_lt_one.trans l),Complex.ofReal_re]

public theorem blowup {k : ℕ} (a : ¬Summable (cost q k 1)) :
    Tendsto (fun x : ℝ ↦ ((-1:ℂ)^k * iteratedDeriv k (Z q) (x:ℂ)).re)
      (𝓝[>] 1) atTop := by
  refine tendsto_atTop.mpr fun C ↦ ?_
  have ex : ∃ u : Finset ℕ, C < ∑ i ∈ u, cost q k 1 i := by
    by_contra! e
    exact a (summable_of_sum_le (fun i ↦ cost_nonneg _ _ i) e)
  obtain ⟨u,p⟩ := ex
  have t := tendsto_finsetSum u fun i _ ↦ (continuous_cost (q := q) k i).tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds (t.eventually_const_lt p),self_mem_nhdsWithin]
    with x e l
  have m := h.signed l k
  exact (le_of_lt e).trans ((m.summable.sum_le_tsum _ (fun i _ ↦ cost_nonneg _ _ i)).trans_eq
    m.tsum_eq)

public theorem singular {k : ℕ} (a : ¬Summable (cost q k 1)) {G : ℂ → ℂ}
    (e : G =ᶠ[𝓝[{s : ℂ | 1 < s.re}] 1] Z q) : ¬AnalyticAt ℂ G 1 := by
  intro u
  have t : Tendsto (fun x : ℝ ↦ ((-1:ℂ)^k * iteratedDeriv k G (x:ℂ)).re)
      (𝓝[>] 1) (𝓝 (((-1:ℂ)^k * iteratedDeriv k G 1).re)) := by
    have X : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    have i (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j G) 1 := by
      induction j with
      | zero => simpa using u
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((i k).continuousAt.tendsto.comp X))
  apply not_tendsto_nhds_of_tendsto_atTop (h.blowup a) _
  refine t.congr' ?_
  obtain ⟨V,m,p,o⟩ := mem_nhdsWithin.mp e
  have C : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  filter_upwards [C.eventually (m.eventually_mem p),self_mem_nhdsWithin] with x v l
  have f : G =ᶠ[𝓝 (x:ℂ)] Z q :=
    mem_of_superset (inter_mem (m.mem_nhds v)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 1 < (x:ℂ).re from l))) o
  rw [f.iteratedDeriv_eq k]

end OnLattice

end
end MandelbrotArea.PositiveZeta
