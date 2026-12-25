module

public import MandelbrotArea.CenterGapBranch
import MandelbrotArea.AllSatellites

/-!
# Cycle data for the multiplier gap at a center

The critical orbit may have a shorter period than the competing cycle.
Only an upper bound on its period is needed for the cardinality comparison
and for the derivative to vanish at every critical orbit point.
-/

open Set Function Metric
open scoped Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open Renorm

variable {c a : ℂ} {p q : ℕ}

private lemma critical_turn (c : ℂ) (i : ℕ) :
    critical i c = point c 0 (i+1) := by
  rw [critical_eq,point,iterate_succ_apply]
  simp [quad]

private lemma repels (hq : 0 < q) (hp : 0 < p) (hc : (quad c)^[q] 0 = 0)
    (zero : mulAt c 0 q = 0) (ex : ExactMark c a p) (ne : mulAt c a p ≠ 0) :
    1 < ‖mulAt c a p‖ := by
  rcases lt_trichotomy ‖mulAt c a p‖ 1 with l|e|g
  · have u : Attracts c a p := ⟨hp,ex.1,_,(state c a p).2,l⟩
    have v : Attracts c 0 q := by
      refine ⟨hq,hc,_,(state c 0 q).2,?_⟩
      change ‖mulAt c 0 q‖ < 1
      rw [zero,norm_zero]
      exact zero_lt_one
    obtain ⟨i,hi,h⟩ := u.same_orbit v
    exact (point_nonzero ne i hi h).elim
  · have z : critical q.pred c = 0 := by
      rw [critical_turn,← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos hq]
      exact hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact (CenterCount.no_neutral (center_integral z)
      (mem_iUnion.mpr ⟨n,a,(state c a _).1.trans ex.1,e⟩)).elim
  · exact g

/-- The competing cycle repels. Its nearest critical orbit points determine
positive radii for the disks of inverse branches. -/
public theorem cycle_data (hq : 0 < q) (qp : q ≤ p) (hc : (quad c)^[q] 0 = 0)
    (ex : ExactMark c a p) (ne : mulAt c a p ≠ 0) :
    1 < ‖mulAt c a p‖ ∧ ∃ (X B : Finset ℂ) (r : ℂ → ℝ),
      X.Nonempty ∧ B.card ≤ X.card ∧ (∀ i, critical i c ∈ B) ∧
      (∀ b ∈ B, ∀ n ≥ p, mulAt c b n = 0) ∧
      ∀ x ∈ X, (quad c)^[p] x = x ∧ mulAt c x p = mulAt c a p ∧
        0 < r x ∧ Expansion.misses c x (r x) ∧ ∃ b ∈ B, dist x b = r x := by
  have hp := hq.trans_le qp
  have zero : mulAt c 0 q = 0 := by
    by_contra h
    exact point_nonzero h 0 hq rfl
  refine ⟨repels hq hp hc zero ex ne,?_⟩
  let X := (Finset.range p).image (point c a)
  let B := (Finset.range q).image (point c 0)
  have inj : InjOn (point c a) ↑(Finset.range p) := by
    intro i hi j hj eq
    rcases Nat.lt_trichotomy i j with l|e|g
    · exact (ex.distinct l (Finset.mem_range.mp hj) eq).elim
    · exact e
    · exact (ex.distinct g (Finset.mem_range.mp hi) eq.symm).elim
  have size : B.card ≤ X.card := by
    unfold X B
    rw [Finset.card_image_of_injOn inj,Finset.card_range]
    exact Finset.card_image_le.trans ((Finset.card_range q).le.trans qp)
  have marked (i : ℕ) : critical i c ∈ B := by
    rw [critical_turn]
    exact Finset.mem_image.mpr ⟨(i+1)%q,Finset.mem_range.mpr (Nat.mod_lt _ hq),
      (show IsPeriodicPt (quad c) q 0 from hc).iterate_mod_apply (i+1)⟩
  have vanishes (b : ℂ) (hb : b ∈ B) (n : ℕ) (hn : p ≤ n) : mulAt c b n = 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    by_contra h
    exact earlier_nonzero h q (qp.trans hn) ((NeutralCycle.weight_turn hq hc i).trans zero)
  have nb : B.Nonempty := ⟨_,marked 0⟩
  choose b hb nearest using fun x : ℂ ↦ B.exists_min_image (dist x) nb
  refine ⟨X,B,fun x ↦ dist x (b x),Finset.image_nonempty.mpr
    (Finset.nonempty_range_iff.mpr hp.ne'),size,marked,vanishes,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have turn := NeutralCycle.weight_turn hp ex.1 i
  refine ⟨(show IsPeriodicPt (quad c) p a from ex.1).apply_iterate i,turn,
    dist_pos.mpr ?_,?_,_,hb _,rfl⟩
  · intro h
    exact ne (turn.symm.trans (vanishes _ (h.symm ▸ hb _) p le_rfl))
  · intro j hj
    rw [mem_ball,dist_comm] at hj
    exact (nearest _ _ (marked j)).not_gt hj

end
end MandelbrotArea.Periods.CenterGap
