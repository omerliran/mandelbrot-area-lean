module

public import MandelbrotArea.SurgeryMobile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform recurrence of dynamical derivatives in every tower time class
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

/-- Deep returns with bounded derivative occur in *every* fixed
renormalization time class, with one universal constant. -/
public theorem aligned :
    ∃ K : ℝ, 0 < K ∧ ∀ {c q U W}, InfiniteReturns c → Level c q U W →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
        ‖point c 0 (n*q)‖ < ε ∧ ‖dyn c (n*q)‖ < K := by
  obtain ⟨K,p,h⟩ := Carve.uniform_return
  refine ⟨K,p,fun {c q U W} u a ε e ↦ frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨δ,buf⟩ := buffer u a
  obtain ⟨j,l,m,t⟩ := frequently_atTop.mp (h c u _ (lt_min e buf.pos)) (N*q)
  have z : point c 0 (j+1) = critical j c := zero_start _ _
  obtain ⟨n,k⟩ := buf.divides (tracks.refl c j buf.pos) le_rfl
    (by rw [z]; exact (lt_min_iff.mp m).2)
  rw [mul_comm] at k
  have v : N*q ≤ n*q := by omega
  refine ⟨n,Nat.le_of_mul_le_mul_right v a.pos,?_⟩
  rw [← k,z]
  exact ⟨(lt_min_iff.mp m).1,t⟩

public lemma approximate (u : InfiniteReturns c) (m : ℕ) (e : 0 < ε) :
    ∀ᶠ z : ℂ in 𝓝 0, dist (mulAt c (quad c z) m) (dyn c m) < ε*‖dyn c m‖ := by
  have d : Continuous (fun z ↦ mulAt c (quad c z) m) :=
    (Expansion.weight_continuous m).comp (continuous_const.prodMk
      (show Continuous (quad c) by unfold quad; fun_prop))
  have l : dist (mulAt c (quad c 0) m) (dyn c m) < ε*‖dyn c m‖ := by
    rw [show quad c 0=c by simp [quad]]
    change dist (dyn c m) (dyn c m) < _
    rw [dist_self]
    exact mul_pos e (norm_pos_iff.mpr (u.nonzero m))
  exact (d.dist continuous_const).continuousAt.eventually (gt_mem_nhds l)

public lemma copy_ratio (u : InfiniteReturns c) (m n : ℕ) :
    dyn c (m+n)/dyn c n = mulAt c (quad c (point c 0 n)) m := by
  have h : quad c (point c 0 n) = point c c n := by
    rw [point,← iterate_succ_apply' (quad c),zero_start,critical_eq,point]
  have y : dyn c (m+n) = mulAt c (point c c n) m * dyn c n :=
    NeutralCycle.weight_add c c m n
  rw [y,h,mul_div_cancel_right₀ _ (u.nonzero n)]

/-- Any finite block of complex derivatives repeats up to an
arbitrarily small relative error and one common factor. -/
public theorem copies :
    ∃ K : ℝ, 0 < K ∧ ∀ {c q U W}, InfiniteReturns c → Level c q U W →
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ᶠ n in atTop,
        ‖point c 0 (n*q)‖ < ε ∧ ‖dyn c (n*q)‖ < K ∧ ∀ m ≤ M,
          dist (dyn c (m+n*q)/dyn c (n*q)) (dyn c m) < ε*‖dyn c m‖ := by
  obtain ⟨K,p,h⟩ := aligned
  refine ⟨K,p,fun {c q U W} u a ε e M ↦ ?_⟩
  have v : ∀ᶠ z : ℂ in 𝓝 0, ∀ m ≤ M,
      dist (mulAt c (quad c z) m) (dyn c m) < ε*‖dyn c m‖ :=
    (eventually_all_finite (finite_Iic M)).mpr fun i _ ↦ approximate u i e
  obtain ⟨r,l,s⟩ := Metric.mem_nhds_iff.mp v
  refine (h u a _ (lt_min e l)).mono ?_
  rintro n ⟨d,b⟩
  refine ⟨(lt_min_iff.mp d).1,b,fun m j ↦ ?_⟩
  rw [copy_ratio u]
  exact s (mem_ball_zero_iff.mpr (lt_min_iff.mp d).2) m j

end Tower

end
end MandelbrotArea.Periods.Surgery
