module

public import MandelbrotArea.CenterDisks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Certificates from successive centers alone

Geometric contraction of successive conformal radii and a bounded
step in the current conformal radius suffice. The limiting parameter
does not occur in these two estimates.
-/

open Filter Metric Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def Successive (U : ℕ → ↑components) (r B : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < B ∧
  ∀ j, jac (U j) ≤ r * jac (U (j+1)) ∧
    dist (central (U j)).val (central (U (j+1))).val * jac (U j) ≤ B

namespace Successive

variable {U : ℕ → ↑components} {r B : ℝ}

private lemma tail (s : Successive U r B) (n k : ℕ) :
    dist (central (U (k+n))).val (central (U (k+1+n))).val ≤ B/jac (U n) * r^k := by
  have p := s.1
  have b := s.2.2.1
  have bound (j : ℕ) : jac (U n) ≤ r^j * jac (U (j+n)) := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (s.2.2.2 (i+n)).1 (by positivity))
  have st := (s.2.2.2 (k+n)).2
  rw [Nat.succ_add]
  refine ((le_div_iff₀ (jac_pos _)).mpr st).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (jac_pos _) (jac_pos _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound k) b.le

public theorem converges (s : Successive U r B) :
    ∃ c : ℂ, Tendsto (fun j ↦ (central (U j)).val) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  exact cauchySeq_of_le_geometric r (B/jac (U 0)) s.2.1 (fun j ↦ s.tail 0 j)

public theorem bounded_score (s : Successive U r B) {c : ℂ}
    (t : Tendsto (fun j ↦ (central (U j)).val) atTop (𝓝 c)) (n : ℕ) :
    score c (U n) ≤ (B/(1-r))^2 := by
  have h := dist_le_of_le_geometric_of_tendsto₀ r (B/jac (U n))
    (f := fun k ↦ (central (U (k+n))).val) s.2.1 (s.tail n) (t.comp (tendsto_add_atTop_nat n))
  rw [zero_add,dist_comm,← div_mul_eq_div_div] at h
  have u : dist c (central (U n)).val * jac (U n) ≤ B/(1-r) := by
    rw [le_div_iff₀ (sub_pos.mpr s.2.1),mul_assoc]
    exact (le_div_iff₀ (mul_pos (jac_pos _) (sub_pos.mpr s.2.1))).mp h
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) u _

public theorem coverage (s : Successive U r B) {c : ℂ}
    (t : Tendsto (fun j ↦ (central (U j)).val) atTop (𝓝 c)) :
    ∃ k : ℕ, (disksAt fun _ ↦ (k:ℝ)).LinearCover c := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((B/(1-r))^2)
  have p := s.2.1
  have mono : StrictMono (fun j ↦ jac (U j)) :=
    strictMono_nat_of_lt_succ fun j ↦ (s.2.2.2 j).1.trans_lt
      (mul_lt_of_lt_one_left (jac_pos _) p)
  refine ⟨k,disksAt_linear U (fun _ _ e ↦ mono.injective (congrArg jac e))
    (fun j ↦ (s.bounded_score t j).trans hk.le) ((sq_nonneg _).trans_lt hk) ?_⟩
  exact Eventually.of_forall fun n ↦ le_mul_of_one_le_right (by positivity)
    (by simp)

end Successive

public theorem successive_null :
    volume {c : ℂ | ∃ (U : ℕ → ↑components) (r B : ℝ), Successive U r B ∧
      Tendsto (fun j ↦ (central (U j)).val) atTop (𝓝 c)} = 0 := by
  have h : ∀ᵐ c : ℂ ∂volume, ∀ k : ℕ, ¬ (disksAt fun _ ↦ (k:ℝ)).LinearCover c :=
    ae_all_iff.mpr fun k ↦ (disksAt fun _ ↦ (k:ℝ)).thin_ae.mono
      fun _ thin ↦ Neighborhoods.no_linear_cover _ thin
  refine measure_mono_null ?_ (ae_iff.mp h)
  rintro c ⟨_,_,_,s,t⟩ hc
  obtain ⟨k,hk⟩ := s.coverage t
  exact hc k hk

end
end MandelbrotArea.Periods
