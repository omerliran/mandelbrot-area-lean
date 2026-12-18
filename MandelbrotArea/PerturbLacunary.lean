module

public import MandelbrotArea.PerturbGaps
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation of points along a convergent sequence with geometrically decreasing distances
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {S : Set ℂ} {Z Y : ℂ → ℂ → ℂ} {V W P : ℂ → ℂ}

variable {T U : Set ℂ} {Q A D : ℂ → ℂ}

variable {X : ℕ → ℂ}

public structure Approach (X : ℕ → ℂ) (a : ℂ) : Prop where
  limit : Tendsto X atTop (𝓝 a)
  miss : ∀ n, X n ≠ a
  shrink : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ᶠ n in atTop, ‖X (n+1)-a‖ ≤ r*‖X n-a‖

public lemma geometric_gap (p : r < 1) (d : ∀ n, ‖X (n+1)-a‖ ≤ r*‖X n-a‖)
    (h : i ≠ j) : (1-r)*‖X i-a‖ ≤ ‖X i-X j‖ := by
  have t : Antitone (fun n ↦ ‖X n-a‖) := antitone_nat_of_succ_le (fun n ↦
    (d n).trans (mul_le_of_le_one_left (norm_nonneg _) p.le))
  have w (m n : ℕ) (q : m < n) : (1-r)*‖X m-a‖ ≤ ‖X m-X n‖ := by
    have b : ‖X n-a‖ ≤ r*‖X m-a‖ := (t (show m+1 ≤ n from q)).trans (d m)
    have e := norm_sub_norm_le (X m-a) (X n-a)
    rw [sub_sub_sub_cancel_right] at e
    linarith only [e,b]
  rcases lt_or_gt_of_ne h with l|l
  · exact w i j l
  rw [norm_sub_rev (X i) (X j)]
  exact (mul_le_mul_of_nonneg_left (t l.le) (by linarith only [p])).trans (w j i l)

public lemma Approach.gap (b : Approach X a) (j : Injective X) (h : AnalyticOnNhd ℂ Q univ)
    (e : Q a = 0) : Gap Q (range X) (range X) := by
  obtain ⟨r,_,l,k⟩ := b.shrink
  obtain ⟨N,d⟩ := eventually_atTop.mp k
  let Y := fun n ↦ X (n+N)
  have t : Tendsto Y atTop (𝓝 a) := b.limit.comp (tendsto_add_atTop_nat N)
  let S := X '' Iio N
  let T := insert a (range Y)
  have g : S.Finite := (finite_Iio N).image _
  have c : IsCompact T := t.isCompact_insert_range
  have f : Disjoint S T := by
    apply disjoint_left.mpr
    rintro x ⟨i,hi,rfl⟩ (eq|⟨n,hn⟩)
    · exact b.miss i eq
    · have eq : n+N = i := j hn
      exact (mem_Iio.mp hi).not_ge (eq ▸ Nat.le_add_left _ _)
  have u : AnalyticOnNhd ℂ (dslope Q a) univ := fun _ hx ↦ (h _ hx).dslope
  obtain ⟨M,m⟩ := c.exists_bound_of_continuousOn (u.continuousOn.mono (subset_univ _))
  have w : Gap Q (range Y) (range Y) := by
    have o : 0 < 1-r := sub_pos.mpr l
    refine ⟨(1+|M|)/(1-r),by positivity,?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    have q := m _ (mem_insert_of_mem a (mem_range_self i))
    have n : Y i ≠ a := b.miss _
    rw [dslope_of_ne _ n,slope_def_field,e,sub_zero,norm_div] at q
    have y := (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr n))).mp q
    have z : ∀ n, ‖Y (n+1)-a‖ ≤ r*‖Y n-a‖ := by
      intro n
      change ‖X (n+1+N)-a‖ ≤ _
      rw [show n+1+N=n+N+1 by omega]
      exact d _ (Nat.le_add_left _ _)
    have s := geometric_gap l z (show i ≠ j from fun w ↦ ne (congrArg Y w))
    refine y.trans ((mul_le_mul_of_nonneg_right (by linarith [le_abs_self M] : M ≤ 1+|M|)
      (norm_nonneg _)).trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ o]
    linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 1+|M|)]
  have y : range X ⊆ S ∪ range Y := by
    rintro _ ⟨i,rfl⟩
    rcases lt_or_ge i N with i'|i'
    · exact .inl ⟨i,i',rfl⟩
    · exact .inr ⟨i-N,by unfold Y; rw [Nat.sub_add_cancel i']⟩
  have inc : range Y ⊆ T := subset_insert _ _
  exact ((Gap.finite g Q).union w
    ((Gap.cross h g.isCompact c f).mono Subset.rfl inc)
    ((Gap.cross h c g.isCompact f.symm).mono inc Subset.rfl)).mono y y

end
end MandelbrotArea.Periods.Perturbation
