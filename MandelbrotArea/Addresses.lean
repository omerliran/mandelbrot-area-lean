module

public import MandelbrotArea.Recognition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Distinguishing different return patterns

The last visit in a block has normalized modulus less than one.
This singles out its length without using any prescribed itinerary.
Consequently the covered set contains a copy of the Baire space as
a set.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Pattern
variable {b d : ℕ → ℕ} {c : ℂ} (p : Pattern b c)
include p

public lemma exit (j : ℕ) : ‖mark c (periods b j) (b j+2)‖ ≤ 1 := by
  obtain ⟨T,base,k,hc⟩ := p.realizes
  obtain ⟨w,hw,rfl⟩ := Nest.box_mem hc j
  have hs := mem_closedBall_zero_iff.mp hw
  have e := Nest.periods_eq base k j
  have h := p.test j
  have n := (p.test (j+1)).next
  rw [periods,← e,(T.W j).next_mark,norm_mul] at n
  rw [← e] at h
  have large := ((T.good j).visit hs h).V_large (T.good j)
  have v : 10 ≤ ‖(T.W j).V w (b j+1)‖ := le_trans (by norm_num : (10:ℝ) ≤ (10/3)^2)
    ((pow_le_pow_right₀ (by norm_num) (show 2 ≤ b j by linarith [p.long j])).trans large)
  have z := ((T.good j).partial_bounds hs (by simp : ‖(0:ℂ)‖ ≤ 12)).2.2
  rw [← e, (T.W j).mark_eq w (b j+1),norm_mul]
  have l := norm_nonneg ((T.W j).spine w 0 (b j+1))
  nlinarith [mul_le_mul_of_nonneg_right v l,mul_le_mul_of_nonneg_right z l]

public lemma le_length (r : Pattern d c) {j : ℕ} (e : periods b j = periods d j) :
    b j ≤ d j := by
  by_contra! h
  have a := (p.test j).follow (d j) h
  rw [e] at a
  have s := norm_sub_norm_le (2:ℂ) (mark c (periods d j) (d j+2))
  rw [norm_sub_rev,show ‖(2:ℂ)‖ = 2 by norm_num] at s
  linarith [r.exit j]

public theorem lengths_unique (r : Pattern d c) : b = d := by
  have q : ∀ j, periods b j = periods d j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have a := le_antisymm (p.le_length r ih) (r.le_length p ih.symm)
      rw [periods,periods,ih,a]
  exact funext fun j ↦ le_antisymm (p.le_length r (q j)) (r.le_length p (q j).symm)

end Pattern

public def code (f : ℕ → ℕ) : ℂ :=
  Classical.choose (pattern_exists_unique (b := fun j ↦ 64 + f j)
    (fun _ ↦ Nat.le_add_right _ _)).exists

public theorem code_pattern (f : ℕ → ℕ) :
    Pattern (fun j ↦ 64 + f j) (code f) :=
  Classical.choose_spec (pattern_exists_unique (b := fun j ↦ 64 + f j)
    (fun _ ↦ Nat.le_add_right _ _)).exists

public theorem code_injective : Injective code := by
  intro b d e
  have p := code_pattern b
  rw [e] at p
  exact funext fun j ↦ Nat.add_left_cancel (congrFun (p.lengths_unique (code_pattern d)) j)

public theorem uncountably_many :
    ¬ {c : ℂ | c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c}.Countable := by
  intro h
  let S := {c : ℂ | c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c}
  let g : (ℕ → ℕ) → S := fun f ↦ ⟨code f, (code_pattern f).coverage⟩
  have i : Injective g := fun _ _ e ↦ code_injective (congrArg Subtype.val e)
  have : Countable S := h
  have : Countable (ℕ → ℕ) := i.countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n,t⟩ := hf (fun k ↦ f k k+1)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrFun t n)

end
end MandelbrotArea.Periods.Renorm
