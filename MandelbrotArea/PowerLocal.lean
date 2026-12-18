module

public import MandelbrotArea.PowerInfinity
public import MandelbrotArea.TraceComponents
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local singularities detected by the critical point

Away from critical returns, the multiplier equation excludes a whole
neighborhood of zero uniformly over nearby parameters. At a critical
return, the difference between the inverse power sum and the trace
of the corresponding higher iterate is bounded.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open NeutralCycle CenterCount

@[expose] public def centerSet (m : ℕ) := params (m-1) 0

public lemma centerSet_iff (p : 0 < m) : c ∈ centerSet m ↔ (quad c)^[m] 0 = 0 := by
  rw [centerSet,mem (Nat.zero_le _),CenterCount.at_zero,← zero_start,Nat.sub_add_cancel p]

public lemma centerSet_sub (p : 0 < m) (l : m ≤ n) :
    centerSet m ⊆ candidates n := by
  intro a h
  rw [centerSet,mem (Nat.zero_le _),CenterCount.at_zero] at h
  exact candidate_iff.mpr ⟨_,by omega,h⟩

public lemma centerSet_test (p : 0 < m) (a : c ∈ centerSet m) : c ∈ test m := by
  have l : mulAt c 0 m = 0 := by
    by_contra h
    exact point_nonzero h 0 p rfl
  exact ⟨0,(state _ _ _).1.trans ((centerSet_iff p).mp a),
    by change ‖mulAt c 0 m‖ < 1; rw [l,norm_zero]; exact zero_lt_one⟩

public lemma power_local (p : 0 < m) (a : c ∉ centerSet m) (k : ℕ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 c, ‖powerTrace m k z‖ ≤ B := by
  have g : NeutralCycle.equation m 0 c ≠ 0 := by
    intro h
    obtain ⟨z,e,d⟩ := (equation_iff p).mp h
    rw [(state _ _ _).1] at e
    exact a ((centerSet_iff p).mpr (zero_cycle p ((fixed_iff p).mpr e) d))
  obtain ⟨δ,u,v⟩ := Metric.mem_nhds_iff.mp
    ((joint m).continuousAt (x:=(0,c)) |>.eventually_ne g)
  refine ⟨2^m*(δ⁻¹)^k,?_⟩
  filter_upwards [ball_mem_nhds c u] with z t
  refine power_bound p u ?_ k
  intro w b
  by_contra! h
  have d : (mulAt z w m,z) ∈ ball ((0,c) : ℂ × ℂ) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨h,mem_ball.mp t⟩
  exact v d ((equation_iff p).mpr ⟨w,(state _ _ _).1.trans ((fixed_iff p).mp b),rfl⟩)

public lemma fixed_inclusion (p : 0 < m) (d : m ∣ n) (s : 0 < n) :
    fixed c m ⊆ fixed c n := by
  intro z h
  have u : IsPeriodicPt (quad c) m z := (fixed_iff p).mp h
  exact (fixed_iff s).mpr (u.trans_dvd d).eq

public lemma repeat_bound (p : 0 < m) (s : 0 < k) (a : c ∈ test m) :
    ‖powerTrace (m*k) 1 c - powerTrace m k c‖ ≤ (2:ℝ)^(m*k) := by
  have d := Nat.mul_pos p s
  have y : fixed c m ⊆ fixed c (m*k) := fixed_inclusion p (dvd_mul_right _ _) d
  have r : powerTrace m k c = ∑ z ∈ fixed c m, (mulAt c z (m*k))⁻¹ := by
    apply Finset.sum_congr rfl
    intro z t
    rw [weight_pow (show point c z m = z from (fixed_iff p).mp t),inv_pow]
  rw [r,powerTrace]
  simp only [pow_one]
  rw [← Finset.sum_sdiff_eq_sub y]
  refine (norm_sum_le _ _).trans (?_ : _ ≤ (2:ℝ)^(m*k))
  calc
    _ ≤ ∑ _z ∈ fixed c (m*k) \ fixed c m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro z t
      rw [norm_inv]
      apply inv_le_one_of_one_le₀
      by_contra! h
      obtain ⟨w,b⟩ := mem_test.mp a
      obtain ⟨t,v⟩ := Finset.mem_sdiff.mp t
      have e : Attracts c z (m*k) :=
        ⟨d,(fixed_iff d).mp t,_,(state _ _ _).2,h⟩
      exact v ((fixed_iff p).mpr (b.fixes e))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (card_max c d)

end
end MandelbrotArea.Periods.Susceptibility
