module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting many small entries using the power sum of their reciprocals
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Rank
noncomputable section


variable {D : ℕ → ℝ} {I : Finset ℕ} {θ κ β K : ℝ}

public lemma peeling (p : 0 < β) (b : 0 < K)
    (h : ∀ J : Finset ℕ, J ⊆ I → J.Nonempty → ∃ i ∈ J, K*J.card^θ < D i) :
    (∑ i ∈ I, (D i)⁻¹ ^ β) ≤
      (∑ i ∈ Finset.range I.card, 1 / ((i+1:ℕ):ℝ)^(θ*β)) / K^β := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|e
    · simp
    obtain ⟨i,m,d⟩ := h I (Finset.Subset.refl _) e
    have g := ih _ (Finset.erase_ssubset m)
      (fun J a ↦ h J (a.trans (Finset.erase_subset _ _)))
    have v : (0:ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr e
    have t := Real.rpow_le_rpow (inv_nonneg.mpr (le_trans (by positivity) d.le))
      (inv_anti₀ (by positivity) d.le) p.le
    rw [← Finset.add_sum_erase I _ m,← Finset.card_erase_add_one m,
      Finset.sum_range_succ,Finset.card_erase_add_one m,add_div,add_comm]
    apply add_le_add g
    rw [Real.inv_rpow (x:=K * (I.card:ℝ)^θ) (by positivity),Real.mul_rpow b.le (by positivity)] at t
    rw [Real.rpow_mul v.le]
    exact t.trans_eq (by rw [mul_inv,one_div,div_eq_mul_inv,mul_comm])

public theorem select (p : 0 < β) (q : 1 < θ*β) (v : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Finset ℕ} {D : ℕ → ℝ},
      κ < ∑ i ∈ I, (D i)⁻¹ ^ β →
      ∃ J : Finset ℕ, J ⊆ I ∧ J.Nonempty ∧ ∀ i ∈ J, D i ≤ K*J.card^θ := by
  let f (i : ℕ) := 1 / ((i+1:ℕ):ℝ)^(θ*β)
  have a : Summable f := (Real.summable_one_div_nat_rpow.mpr q).comp_injective
    (i:=fun i : ℕ ↦ i+1) fun _ _ t ↦ Nat.succ.inj t
  let T := ∑' i, f i
  have t : 0 ≤ T := tsum_nonneg fun i ↦ by unfold f; positivity
  let K := ((T+1)/κ)^β⁻¹
  have k : 0 < K := by unfold K; positivity
  refine ⟨K,k,?_⟩
  intro I D z
  by_contra! h
  have w := peeling p k h
  apply z.not_ge
  refine w.trans ?_
  show (∑ i ∈ Finset.range I.card, f i)/K^β ≤ κ
  rw [div_le_iff₀ (by positivity),show K^β = (T+1)/κ from
    Real.rpow_inv_rpow (by positivity) p.ne',mul_div_cancel₀ _ v.ne']
  exact (a.sum_le_tsum _ (fun i _ ↦ by unfold f; positivity)).trans (by unfold T; linarith)

public theorem subroot (w : 2 < β) (v : 0 < κ) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < K ∧ ∀ {I : Finset ℕ} {D : ℕ → ℝ},
      κ < ∑ i ∈ I, (D i)⁻¹ ^ β →
      ∃ J : Finset ℕ, J ⊆ I ∧ J.Nonempty ∧ ∀ i ∈ J, D i ≤ K*J.card^θ := by
  have p : 0 < β := by linarith
  obtain ⟨θ,l,h⟩ := exists_between (show 1/β < 1/2 from
    one_div_lt_one_div_of_lt (by norm_num) w)
  obtain ⟨K,b,r⟩ := select p ((div_lt_iff₀ p).mp l) v
  exact ⟨θ,K,(by positivity : 0 < 1/β).trans l,h,b,r⟩

end
end MandelbrotArea.Rank
