module

public import MandelbrotArea.UniformRate
public import MandelbrotArea.JuliaNearby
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
# Return towers escape every bounded range of periods

The estimate holds locally uniformly around a parameter at which
the indicated cycles are repelling. In particular it holds at every
infinitely renormalizable parameter, without an assumed sequence
of nested restrictions or a lower bound on annulus moduli.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Separation

public theorem small_multiplier (p : 0 < i) (v : 1 < r) :
    ∃ N, ∀ a q, N ≤ q → ∀ U V, Level a q U V → ∀ x ∈ tower a q U,
      point a x i = x → ‖mulAt a x i‖ ≤ r := by
  obtain ⟨L,k⟩ := uniform_rate
  obtain ⟨n,w⟩ := pow_unbounded_of_one_lt 2 v
  have n' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at w)
  refine ⟨capacity (i*n) L * (i*n) + 1,fun a q b U V s x d f ↦ ?_⟩
  by_contra! h
  have t : point a x (i*n) = x := by rw [point,iterate_mul]; exact iterate_fixed f n
  have u : 2 < ‖mulAt a x (i*n)‖ := by
    rw [NeutralCycle.weight_pow f,norm_pow]
    exact w.trans_le (pow_le_pow_left₀ (by linarith) h.le n)
  exact Nat.not_lt_of_ge (rotation_bound s (k a (param s)) d (by positivity) t u) b

public lemma multiplier_floor (a : ∀ x, point c x i = x → 1 < ‖mulAt c x i‖) :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ z in 𝓝 c, ∀ x ∈ Julia.body z, point z x i = x → r < ‖mulAt z x i‖ := by
  have D : Continuous (fun w : ℂ × ℂ ↦ ‖mulAt w.1 w.2 i‖) := (continuous_orbit i).snd.norm
  have F : Continuous (fun w : ℂ × ℂ ↦ point w.1 w.2 i) := by
    simpa only [point,(state _ _ _).1] using (continuous_orbit i).fst
  have b : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ Julia.body c, point c x i = x → r < ‖mulAt c x i‖ := by
    let S := closedBall (0:ℂ) 2 ∩ {x | point c x i = x}
    have k : IsCompact S := (isCompact_closedBall _ _).inter_right
      (isClosed_eq (entire c i).continuous continuous_id)
    rcases S.eq_empty_or_nonempty with j|j
    · refine ⟨2,by norm_num,fun x m f ↦ ?_⟩
      exact (notMem_empty x (j ▸ (show x ∈ S from ⟨mem_closedBall_zero_iff.mpr (m 0),f⟩))).elim
    obtain ⟨x,u,t⟩ := k.exists_isMinOn j (show Continuous (fun x ↦ ‖mulAt c x i‖) from
      D.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨r,p,v⟩ := exists_between (a x u.2)
    exact ⟨r,p,fun _ m f ↦ v.trans_le (t ⟨mem_closedBall_zero_iff.mpr (m 0),f⟩)⟩
  obtain ⟨r,p,t⟩ := b
  refine ⟨r,p,Julia.transfer ?_⟩
  intro x m
  by_cases j : point c x i = x
  · exact ((D.tendsto _).eventually_const_lt (t x m j)).mono fun _ h _ ↦ h
  exact ((isOpen_ne_fun F continuous_snd).eventually_mem (x:=(c,x)) j).mono
    fun _ h v ↦ (h v).elim

public theorem high_near (p : 0 < i) (a : ∀ x, point c x i = x → 1 < ‖mulAt c x i‖) :
    ∃ N, ∀ᶠ z in 𝓝 c, ∀ q ≥ N, ∀ U V, Level z q U V → ∀ x ∈ tower z q U,
      point z x i ≠ x := by
  obtain ⟨r,t,b⟩ := multiplier_floor a
  obtain ⟨N,l⟩ := small_multiplier p t
  refine ⟨N,?_⟩
  filter_upwards [b] with z w q k U V s x d j
  exact (w x ((family_tower s).sub d) j).not_ge (l z q k U V s x d j)

public theorem high_periods (s : InfiniteReturns c) (m : ℕ) :
    ∃ N, ∀ᶠ z in 𝓝 c, ∀ q ≥ N, ∀ U V, Level z q U V → ∀ x ∈ tower z q U,
      ∀ i, 0 < i → i ≤ m → point z x i ≠ x := by
  induction m with
  | zero => exact ⟨0,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ p l ↦ (p.not_ge l).elim⟩
  | succ m ih =>
    obtain ⟨N,d⟩ := ih
    obtain ⟨L,h⟩ := high_near (Nat.succ_pos m) (fun _ ↦ all_repelling s (Nat.succ_pos m))
    refine ⟨max N L,?_⟩
    filter_upwards [d,h] with z a b q l U V g x r i p v
    rcases v.eq_or_lt with rfl|v
    · exact b _ ((le_max_right _ _).trans l) U V g x r
    exact a _ ((le_max_left _ _).trans l) U V g x r _ p (Nat.le_of_lt_succ v)

end
end MandelbrotArea.Periods.Renorm.Envelope
