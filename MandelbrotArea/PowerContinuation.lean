module

public import MandelbrotArea.PowerRegular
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuing the inverse multiplier sums

On a small neighborhood of a parameter outside the finite exceptional
set, all fixed points of the chosen iterate move along distinct analytic
branches. This justifies analytic continuation of the symmetric sum.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open NeutralCycle

@[expose] public def powerTrace (m k : ℕ) (c : ℂ) :=
  ∑ z ∈ fixed c m, (mulAt c z m)⁻¹ ^ k

public lemma branch (p : 0 < m) (a : c ∉ forbidden m) (d : z ∈ fixed c m) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b c ∧ b c = z ∧ ∀ᶠ v in 𝓝 c, b v ∈ fixed v m := by
  have q : dz (displacement m) (c,z) ≠ 0 := by
    rw [dz_displacement]
    exact sub_ne_zero.mpr (regular_mul p a d)
  obtain ⟨G,h,e,_,k⟩ := chart_parameter (an_displacement m (c,z))
    (sub_eq_zero.mpr ((fixed_iff p).mp d)) q
  let b := fun s ↦ (G s).2
  refine ⟨b,analyticAt_snd.comp h,congrArg Prod.snd e,?_⟩
  filter_upwards [k] with s u
  rw [Prod.mk.injEq] at u
  have t : (quad (G s).1)^[m] (b s) = b s := sub_eq_zero.mp u.1
  rw [fixed_iff p]
  rwa [u.2] at t

public lemma power_analytic (p : 0 < m) (a : c ∉ forbidden m) (k : ℕ) :
    AnalyticAt ℂ (powerTrace m k) c := by
  choose! b h e t using fun z (d : z ∈ fixed c m) ↦ branch p a d
  have l : AnalyticAt ℂ
      (fun v ↦ ∑ z ∈ fixed c m, (mulAt v (b z v) m)⁻¹ ^ k) c := by
    apply Finset.analyticAt_fun_sum
    intro z d
    have u : AnalyticAt ℂ (fun v ↦ mulAt v (b z v) m) c :=
      (an_weight m _).comp (analyticAt_id.prod (h z d))
    exact (u.fun_inv (by dsimp; rw [e _ d]; exact nz_mul p a d)).fun_pow k
  apply l.congr
  have r : ∀ᶠ v in 𝓝 c, ∀ z ∈ fixed c m, ∀ w ∈ fixed c m, b z v = b w v → z = w := by
    refine (Finset.eventually_all _).mpr fun z d ↦ (Finset.eventually_all _).mpr fun w u ↦ ?_
    by_cases v : z = w
    · exact .of_forall fun _ _ ↦ v
    have q := ((h z d).continuousAt.sub (h w u).continuousAt).eventually_ne
      (y:=0) (by rw [Pi.sub_apply,e _ d,e _ u]; exact sub_ne_zero.mpr v)
    exact q.mono fun _ g x ↦ False.elim (g (sub_eq_zero.mpr x))
  filter_upwards [r,(Finset.eventually_all _).mpr t] with v y s
  have i : InjOn (fun z ↦ b z v) ↑(fixed c m) := fun _ d _ u ↦ y _ d _ u
  have j : (fixed c m).image (fun z ↦ b z v) = fixed v m :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr s)
      (by rw [Finset.card_image_iff.mpr i,card_regular p a]; exact card_max _ p)
  rw [powerTrace,← j,Finset.sum_image i]

public lemma large_repels (a : 6 < ‖c‖) : Repelling c := by
  intro i p z e
  by_contra! u
  exact a.not_ge (Dirichlet.parameter_norm p e (u.trans (by norm_num)))

public lemma power_one (s : Repelling c) (n : ℕ) :
    powerTrace (n+1) 1 c = trace (n+1) c := by
  rw [periodic_trace s,powerTrace,cycleTrace]
  simp only [pow_one]

public theorem regular_trace (a : c ∉ forbidden (n+1)) :
    powerTrace (n+1) 1 c = trace (n+1) c := by
  have l : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have u := ((forbidden_finite (Nat.succ_pos n)).countable.isConnected_compl_of_one_lt_rank l).2
  have d : AnalyticOnNhd ℂ (powerTrace (n+1) 1) (forbidden (n+1))ᶜ :=
    fun _ b ↦ power_analytic (Nat.succ_pos n) b 1
  have t : AnalyticOnNhd ℂ (trace (n+1)) (forbidden (n+1))ᶜ :=
    fun _ b ↦ outside_analytic (fun g ↦ b (.inr g))
  have q : 6 < ‖(7:ℂ)‖ := by norm_num
  refine d.eqOn_of_preconnected_of_eventuallyEq t u
    (permitted (large_repels q) (Nat.succ_pos _)) ?_ a
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds q)]
    with z b using power_one (large_repels b) n

end
end MandelbrotArea.Periods.Susceptibility
