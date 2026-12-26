module

public import MandelbrotArea.StationaryFrame
import MandelbrotArea.AllSatellites
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Derivative scales and labels along two periods

Each crossing of the original marking contributes exactly one copy
of the multiplier modulus. In two periods a backward chain visits any
given label at most twice when the starting node is omitted.
-/

open Function

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z : ℂ} {p i j k l m : ℕ} {r : ℕ → ℝ}

/-- The multiplier of one return is unchanged by shifting the mark. -/
public lemma turn (e : ExactMark c z p) (hp : 0 < p) (i : ℕ) :
    mulAt c (point c z i) p = mulAt c z p :=
  NeutralCycle.weight_turn hp e.1 i

/-- Exact scale transport for any number of forward steps. -/
public lemma ratio_eq (e : ExactMark c z p) (hp : 0 < p)
    (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖) (hi : i < p) (l : ℕ) :
    ‖mulAt c (point c z i) l‖ * r i =
      ‖mulAt c z p‖ ^ ((i+l)/p) * r ((i+l)%p) := by
  have step : mulAt c z (i+l) = mulAt c (point c z i) l * mulAt c z i := by
    rw [Nat.add_comm,NeutralCycle.weight_add]
  have split (n : ℕ) : mulAt c z n = mulAt c z (n%p) * mulAt c z p ^ (n/p) := by
    have per : point c z (p * (n/p)) = z :=
      (show IsPeriodicPt (quad c) p z from e.1).mul_const _
    calc
      _ = mulAt c z (n%p + p * (n/p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [NeutralCycle.weight_add,per,NeutralCycle.weight_pow e.1]
  rw [s i hi,s _ (Nat.mod_lt _ hp),mul_left_comm _ (r 0),← norm_mul,← step,
    split,norm_mul,norm_pow]
  ring

/-- The normalized derivative crosses the initial mark at most twice. -/
public theorem ratios (e : ExactMark c z p) (hp : 0 < p) (h : 1 ≤ ‖mulAt c z p‖)
    (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖) (fr : Frame c z p r)
    (hi : i < p) (hl : l ≤ 2*p) :
    r ((i+l)%p) ≤ ‖mulAt c (point c z i) l‖ * r i ∧
      ‖mulAt c (point c z i) l‖ * r i ≤ ‖mulAt c z p‖^2 * r ((i+l)%p) := by
  rw [ratio_eq e hp s hi l]
  have pos := (fr _ (Nat.mod_lt (i+l) hp)).1.le
  have bound : (i+l)/p ≤ 2 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  exact ⟨le_mul_of_one_le_left pos (one_le_pow₀ h),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h bound) pos⟩

/-- Cycle index of the node at depth j in a chain ending at mark k. -/
@[expose] public def label (p k j : ℕ) := (k+2*p-j)%p

public lemma label_lt (hp : 0 < p) (k j : ℕ) : label p k j < p :=
  Nat.mod_lt _ hp

public lemma label_add (hk : k < p) (hj : j ≤ 2*p) : (label p k j + j)%p = k := by
  rw [label,Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hk]

/-- Following the forward orbit from the depth-j label returns to the
chosen mark after exactly the specified number of steps. -/
public lemma point_label (e : ExactMark c z p) (hk : k < p) (hj : j ≤ 2*p) :
    point c (point c z (label p k j)) j = point c z k := by
  have per : IsPeriodicPt (quad c) p z := e.1
  unfold point
  rw [← iterate_add_apply,Nat.add_comm,← per.iterate_mod_apply (label p k j + j),
    label_add hk hj]

/-- The derivative from a backward node to its target in the frame. -/
public lemma label_ratios (e : ExactMark c z p) (h : 1 ≤ ‖mulAt c z p‖)
    (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖) (fr : Frame c z p r)
    (hk : k < p) (hj : j ≤ 2*p) :
    r k ≤ ‖mulAt c (point c z (label p k j)) j‖ * r (label p k j) ∧
      ‖mulAt c (point c z (label p k j)) j‖ * r (label p k j) ≤ ‖mulAt c z p‖^2 * r k := by
  have hp : 0 < p := Nat.zero_lt_of_lt hk
  simpa only [label_add hk hj] using ratios e hp h s fr (label_lt hp k j) hj

/-- In the first m positive depths the quotient of the zero-based
index by p distinguishes the occurrences of a fixed label. -/
public theorem label_count (hk : k < p) (hm : m ≤ 2*p) (i : ℕ) :
    ((Finset.range m).filter fun j ↦ label p k (j+1) = i).card ≤ 2 := by
  let S := (Finset.range m).filter fun j ↦ label p k (j+1) = i
  have hp : 0 < p := Nat.zero_lt_of_lt hk
  have lt (j : ℕ) (hj : j ∈ S) : j < 2*p :=
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).trans_le hm
  have eq (j : ℕ) (hj : j ∈ S) : (i+(j+1))%p = k := by
    rw [← (Finset.mem_filter.mp hj).2]
    exact label_add hk (lt j hj)
  refine (Finset.card_le_card_of_injOn (s := S) (t := Finset.range 2)
    (fun j ↦ j/p) ?_ ?_).trans_eq (Finset.card_range 2)
  · exact fun j hj ↦ Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (lt j hj))
  intro a ha b hb same
  have mod : a%p = b%p := Nat.ModEq.add_right_cancel' 1
    (Nat.ModEq.add_left_cancel' i ((eq a ha).trans (eq b hb).symm))
  have h := Nat.mod_add_div a p
  rw [mod,show a/p = b/p from same,Nat.mod_add_div] at h
  exact h.symm

end
end MandelbrotArea.Periods.Stationary
