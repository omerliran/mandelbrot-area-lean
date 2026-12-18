module

public import MandelbrotArea.RealTurn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Finite intervals carried around a real cycle

At a fixed period q the two endpoints at phase i come from the first
two visits. The next iterate maps each interval onto the next one, with
the last interval allowed to stay on one side of the critical point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def realMap (c z : ℝ) := z^2+c
@[expose] public def lo (c : ℝ) (q i : ℕ) := min (Q c i) (Q c (i+q))
@[expose] public def hi (c : ℝ) (q i : ℕ) := max (Q c i) (Q c (i+q))
@[expose] public def tile (c : ℝ) (q i : ℕ) := Icc (lo c q i) (hi c q i)
@[expose] public def width (c : ℝ) (q i : ℕ) := hi c q i - lo c q i
@[expose] public def far (c : ℝ) (q i : ℕ) := max |Q c i| |Q c (i+q)|

variable {c z : ℝ} {q i : ℕ}

public lemma ordered (c : ℝ) (q i : ℕ) : lo c q i ≤ hi c q i :=
  (min_le_left _ _).trans (le_max_left _ _)

public lemma ends (c : ℝ) (q i : ℕ) :
    lo c q i = Q c i ∧ hi c q i = Q c (i+q) ∨
    lo c q i = Q c (i+q) ∧ hi c q i = Q c i := by
  rcases le_total (Q c i) (Q c (i+q)) with h|h
  · exact Or.inl ⟨min_eq_left h,max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h,max_eq_left h⟩

public lemma width_eq (c : ℝ) (q i : ℕ) : width c q i = |Q c i-Q c (i+q)| := by
  rw [width,hi,lo,max_sub_min_eq_abs,abs_sub_comm]

public lemma tile_uIcc (c : ℝ) (q i : ℕ) :
    tile c q i = uIcc (Q c i) (Q c (i+q)) := rfl

public lemma mem_iff : z ∈ tile c q i ↔
    Q c i ≤ z ∧ z ≤ Q c (i+q) ∨ Q c (i+q) ≤ z ∧ z ≤ Q c i := Set.mem_uIcc

public lemma in_first (c : ℝ) (q i : ℕ) : Q c i ∈ tile c q i :=
  ⟨min_le_left _ _,le_max_left _ _⟩

public lemma in_last (c : ℝ) (q i : ℕ) : Q c (i+q) ∈ tile c q i :=
  ⟨min_le_right _ _,le_max_right _ _⟩

public lemma inside_far (hz : z ∈ tile c q i) : |z| ≤ far c q i := by
  have a : |Q c i| ≤ far c q i := le_max_left _ _
  have b : |Q c (i+q)| ≤ far c q i := le_max_right _ _
  rw [abs_le] at a b ⊢
  rcases mem_iff.mp hz with h|h
  · exact ⟨a.1.trans h.1,h.2.trans b.2⟩
  · exact ⟨b.1.trans h.1,h.2.trans a.2⟩

public lemma start_lo (c : ℝ) (q : ℕ) : lo c q 1 = c := by
  change min (Q c (0+1)) (Q c (1+q)) = c
  rw [add_comm 1 q,Q_next,Q_next,Q_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact min_eq_left (by linarith [sq_nonneg (Q c q)])

public lemma start_hi (c : ℝ) (q : ℕ) : hi c q 1 = (Q c q)^2+c := by
  change max (Q c (0+1)) (Q c (1+q)) = _
  rw [add_comm 1 q,Q_next,Q_next,Q_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact max_eq_right (by linarith [sq_nonneg (Q c q)])

public lemma start_width (c : ℝ) (q : ℕ) : width c q 1 = |Q c q|^2 := by
  rw [width,start_hi,start_lo,add_sub_cancel_right,sq_abs]

public lemma image_ends (c : ℝ) (q i : ℕ) :
    tile c q (i+1) = uIcc (realMap c (lo c q i)) (realMap c (hi c q i)) := by
  rw [tile_uIcc,Nat.succ_add,Q_next,Q_next]
  rcases ends c q i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]; rfl
  · rw [a,b,uIcc_comm]; rfl

public lemma step_surj (c : ℝ) (q i : ℕ) :
    tile c q (i+1) ⊆ realMap c '' tile c q i := by
  rw [image_ends,tile,← uIcc_of_le (ordered c q i)]
  exact intermediate_value_uIcc (show Continuous (realMap c) from
    (continuous_id.pow 2).add continuous_const).continuousOn

/-- A certificate using just the first two laps. -/
public structure Track (c : ℝ) (q : ℕ) : Prop where
  pos : 0 < q
  closer : |Q c (q+q)| < |Q c q|
  sides : ∀ {i}, 0 < i → i < q → |Q c q| < lo c q i ∨ hi c q i < -|Q c q|

namespace Row

variable (r : Row c q)
include r

public lemma close : far c q q = |Q c q| := by
  have h := r.radius 2
  rw [mul_two] at h
  exact max_eq_left h

public lemma crosses : 0 ∈ tile c q q := by
  have t := r.second_upper
  rw [Y,X,mul_two] at t
  rcases div_neg_iff.mp t with h|h
  · exact mem_iff.mpr (Or.inl ⟨h.2.le,h.1.le⟩)
  · exact mem_iff.mpr (Or.inr ⟨h.1.le,h.2.le⟩)

public lemma sides (p : 0 < i) (l : i < q) :
    |Q c q| < lo c q i ∨ hi c q i < -|Q c q| := by
  have d : HasLevel (c:ℂ) q := r.level.resolve_left (by omega)
  have t : ¬ q ∣ i := fun h ↦ l.not_ge (Nat.le_of_dvd p h)
  have a := Doubling.strict_visits r.infinite d dvd_rfl t
  have b := Doubling.strict_visits r.infinite d dvd_rfl
    (show ¬q ∣ i+q by simpa using t)
  rw [Q_norm,Q_norm] at a b
  rcases r.signs p l with h|h
  · have u := h 0
    have v := h 1
    rw [mul_zero,add_zero] at u
    rw [mul_one] at v
    rw [abs_of_nonneg u] at a
    rw [abs_of_nonneg v] at b
    exact Or.inl (lt_min a b)
  · have u := h 0
    have v := h 1
    rw [mul_zero,add_zero] at u
    rw [mul_one] at v
    rw [abs_of_nonpos u] at a
    rw [abs_of_nonpos v] at b
    exact Or.inr (max_lt (by linarith) (by linarith))

public theorem track : Track c q := by
  refine ⟨r.pos,?_,r.sides⟩
  have h : |Y c q 2| < 1 := abs_lt.mpr ⟨r.second_lower,by linarith [r.second_upper]⟩
  rwa [Y,X,mul_two,abs_div,div_lt_iff₀ (abs_pos.mpr (r.nonzero _ r.pos)),one_mul] at h

public lemma flips : Q c (q+q)*Q c q < 0 := by
  have h := r.second_upper
  rw [Y,X,mul_two,div_neg_iff] at h
  rcases h with h|h
  · exact mul_neg_of_pos_of_neg h.1 h.2
  · exact mul_neg_of_neg_of_pos h.1 h.2

end Row

namespace Track
variable (r : Track c q)
include r

public lemma nonzero : Q c q ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt r.closer)
public lemma close : far c q q = |Q c q| := max_eq_left r.closer.le

omit r in
public lemma crosses (h : Q c (q+q)*Q c q < 0) : 0 ∈ tile c q q := by
  rcases mul_neg_iff.mp h with h|h
  · exact mem_iff.mpr (Or.inl ⟨h.2.le,h.1.le⟩)
  · exact mem_iff.mpr (Or.inr ⟨h.1.le,h.2.le⟩)

public lemma side (p : 0 < i) (l : i < q) : 0 < lo c q i ∨ hi c q i < 0 := by
  rcases r.sides p l with t|t
  · exact Or.inl ((abs_nonneg _).trans_lt t)
  · exact Or.inr (t.trans_le (neg_nonpos.mpr (abs_nonneg _)))

public lemma step (p : 0 < i) (l : i < q) :
    MapsTo (realMap c) (tile c q i) (tile c q (i+1)) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  rw [image_ends]
  rcases r.side p l with h|h
  · exact mem_uIcc_of_le (add_le_add_left (pow_le_pow_left₀ h.le a _) _)
      (add_le_add_left (pow_le_pow_left₀ (h.le.trans a) b _) _)
  · rw [uIcc_comm]
    have u : (hi c q i)^2 ≤ x^2 := by nlinarith
    have v : x^2 ≤ (lo c q i)^2 := by nlinarith
    exact mem_uIcc_of_le (add_le_add_left u _) (add_le_add_left v _)

public lemma last_image (h : 0 ∈ tile c q q) : realMap c '' tile c q q = tile c q 1 := by
  rw [show tile c q 1 = Icc (lo c q 1) (hi c q 1) from rfl,start_lo,start_hi]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have t := inside_far hx
    rw [r.close] at t
    exact ⟨by dsimp [realMap]; linarith [sq_nonneg x],add_le_add_left (sq_le_sq.mpr t) _⟩
  · have b := intermediate_value_uIcc (a := (0:ℝ)) (b := Q c q)
      (show Continuous (realMap c) from (continuous_id.pow 2).add continuous_const).continuousOn
    have a : realMap c 0 = c := by simp [realMap]
    rw [a,uIcc_of_le (show c ≤ realMap c (Q c q) by
      dsimp [realMap]; linarith [sq_nonneg (Q c q)])] at b
    exact b.trans (image_mono (ordConnected_Icc.uIcc_subset h (in_first c q q)))

end Track

end RealBounds

end
end MandelbrotArea.Periods.Renorm
