module

public import MandelbrotArea.Expansion
public import MandelbrotArea.Neutral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A smaller set carrying the entire exceptional area

Discard the neutral curves, postcritically finite parameters, and points
where the estimates obtained by differentiation of measure fail.
-/

open Set Filter MeasureTheory Polynomial

namespace MandelbrotArea.Periods
noncomputable section

private def criticalPoly : ℕ → ℂ[X]
  | 0 => X
  | n+1 => criticalPoly n ^ 2 + X

private lemma eval_critical (n : ℕ) (c : ℂ) :
    (criticalPoly n).eval c = critical n c := by
  induction n with
  | zero => simp [criticalPoly, critical]
  | succ n ih => simp [criticalPoly, critical, ih]

private lemma degree_critical (n : ℕ) : (criticalPoly n).natDegree = 2^n := by
  induction n with
  | zero => simp [criticalPoly]
  | succ n ih =>
    rw [criticalPoly, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, ih, pow_succ']
    rw [natDegree_X, natDegree_pow, ih]
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega

/-- Any given collision of distinct critical iterates occurs at only
finitely many parameters. -/
public lemma collision_finite {n m : ℕ} (hne : n ≠ m) :
    {c : ℂ | critical n c = critical m c}.Finite := by
  have ne : criticalPoly n - criticalPoly m ≠ 0 := by
    intro e
    have he := congrArg natDegree (sub_eq_zero.mp e)
    rw [degree_critical, degree_critical] at he
    exact hne ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective he)
  exact (finite_setOfPred_isRoot ne).subset fun c hc ↦ by
    simpa only [mem_ofPred, IsRoot, eval_sub, eval_critical, sub_eq_zero] using hc

/-- The critical orbit is infinite at almost every parameter. -/
public theorem aperiodic_ae : ∀ᵐ c : ℂ ∂volume, Function.Injective (fun n ↦ critical n c) := by
  unfold Function.Injective
  simp only [ae_all_iff]
  intro n m
  by_cases e : n = m
  · exact Eventually.of_forall fun _ _ ↦ e
  rw [ae_iff]
  exact measure_mono_null (fun _ h ↦ by simpa [e] using h) ((collision_finite e).measure_zero _)

/-- All periodic points are strictly repelling. -/
@[expose] public def Repelling (c : ℂ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ z, (orbit c z q).1 = z → 1 < ‖(orbit c z q).2‖

public lemma repelling_of_exceptional {c : ℂ} (hc : c ∈ exceptional) (hne : c ∉ neutral) :
    Repelling c := by
  rintro (_|n) hq z hz
  · exact False.elim (lt_irrefl _ hq)
  rcases lt_trichotomy 1 ‖(orbit c z (n+1)).2‖ with h|h|h
  · exact h
  · exact False.elim (hne (mem_iUnion.mpr ⟨n, z, hz, h.symm⟩))
  · exact False.elim (hc.2 (mem_iUnion.mpr ⟨n+1, z, hz, h⟩))

public lemma exceptional_of_repelling {c : ℂ} (hc : c ∈ M) (h : Repelling c) :
    c ∈ exceptional := by
  refine ⟨hc, fun ht ↦ ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp ht
  obtain ⟨z, hz, small⟩ := hq
  cases q with
  | zero => simp [orbit] at small
  | succ n => exact (h _ (Nat.succ_pos n) z hz).not_ge small.le

/-- No hypothesis on density of hyperbolicity or the area of the
boundary is used. Cancellation is a necessary condition if expansion
occurs. -/
@[expose] public def residual : Set ℂ :=
  {c | c ∈ M ∧ Repelling c ∧ Function.Injective (fun n ↦ critical n c) ∧
    ThickAt exceptional c ∧ Subexponential c ∧
    (Expanding c → HasSum (fun n ↦ (dyn c n)⁻¹) 0)}

public theorem exceptional_ae_residual : exceptional =ᵐ[volume] residual := by
  rw [eventuallyEqSet_iff]
  have hn : ∀ᵐ c : ℂ ∂volume, c ∉ neutral := by
    simpa [ae_iff] using neutral_null
  have hd := (ae_restrict_iff' exceptional_measurable).mp (thick_ae exceptional)
  filter_upwards [hn, hd, aperiodic_ae] with c hn hd hi
  constructor
  · intro hc
    have slow := slow_of_thick (show exceptional ⊆ M from sdiff_subset) hc (hd hc)
    exact ⟨hc.1, repelling_of_exceptional hc hn, hi, hd hc, slow, cancellation slow⟩
  · exact fun h ↦ exceptional_of_repelling h.1 h.2.1

public theorem exceptional_reduction : volume exceptional = volume residual :=
  measure_congr exceptional_ae_residual

end
end MandelbrotArea.Periods
