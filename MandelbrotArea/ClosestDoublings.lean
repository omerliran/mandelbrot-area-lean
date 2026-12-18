module

public import MandelbrotArea.SharpRatio
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recognition using the original critical orbit

Only three unsigned distances per level are needed for real parameters.
Equivalently, the successive strict record returns occur precisely at
powers of two. This gives the parameter coverage inequality with no
distortion, depth, or numerical rate assumed in the hypothesis.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

@[expose] public def distance (c : ℂ) (n : ℕ) := ‖(quad c)^[n] 0‖

@[expose] public def Closer (c : ℂ) := ∀ j : ℕ,
  distance c (2^(j+1)) < distance c (2^j) ∧
  distance c (2^(j+1)) < distance c (3*2^j)

@[expose] public def Records (c : ℂ) := ∀ j : ℕ, ∀ i : ℕ, 0 < i → i < 2^(j+1) → i ≠ 2^j →
  distance c (2^j) < distance c i

public lemma Records.closer {c : ℂ} (d : Records c) : Closer c := by
  intro j
  have s : (0:ℕ) < 2^j := by positivity
  have u := d (j+1)
  rw [pow_succ 2 (j+1),pow_succ 2 j] at u
  rw [pow_succ 2 j]
  exact ⟨u _ s (by omega) (by omega),u _ (by omega) (by omega) (by omega)⟩

public lemma height (t : ℝ) (j : ℕ) :
    (quad (-(t:ℂ)))^[2^j] 0 = orient j (p j t) := by
  rw [← time_succ,zero_start,reflected,orient]

public lemma norm_height (t : ℝ) (j : ℕ) :
    distance (-(t:ℂ)) (2^j) = |p j t| := by
  rw [distance,height,orient_norm,Complex.norm_real,Real.norm_eq_abs]

public lemma norm_third (t : ℝ) (j : ℕ) :
    distance (-(t:ℂ)) (3*2^j) = |G j t (p (j+1) t ^ 2)| := by
  have q : 3*2^j = (2:ℕ)^j + 2^(j+1) := by rw [pow_succ]; omega
  have u := phase_value (j+1) t 0
  simp only [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),← show p (j+1) t =
    G (j+1) t 0 from rfl] at u
  rw [distance,q,iterate_add_apply,u,phase_value,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,mul_pow,
    show ((-1:ℝ)^(j+1+1))^2 = 1 by rw [← pow_mul,mul_comm (j+1+1),pow_mul]; norm_num,
    one_mul]

public theorem closer_iff (t : ℝ) : Closer (-(t:ℂ)) ↔ Itinerary t := by
  simp only [Closer,norm_height,norm_third,← turns_iff,Turns]

public theorem Itinerary.records {t : ℝ} (d : Itinerary t) : Records (-(t:ℂ)) := by
  intro j i p l b
  rw [pow_succ] at l
  rw [norm_height,abs_of_pos (d j).1]
  have all (k : ℕ) : ∃ x : ℝ, (quad (-(t:ℂ)))^[k] 0 = (x:ℂ) := by
    induction k with
    | zero => exact ⟨0,Complex.ofReal_zero.symm⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨x^2 + -t,by rw [iterate_succ_apply',hx,quad]; push_cast; rfl⟩
  by_contra! q
  obtain ⟨x,hx⟩ := all i
  have m : (quad (-(t:ℂ)))^[i] 0 ∈ core t j := by
    rw [distance,hx,Complex.norm_real,Real.norm_eq_abs] at q
    exact ⟨x,abs_le.mp q,hx.symm⟩
  rcases lt_or_gt_of_ne b with a|a
  · exact d.avoid j i p a 0 (d.real_zero j) m
  · rw [← Nat.sub_add_cancel a.le,iterate_add_apply] at m
    exact d.avoid j (i-2^j) (by omega) (by omega) _ (d.maps j (d.real_zero j)) m

public theorem records_iff (t : ℝ) : Records (-(t:ℂ)) ↔ Itinerary t :=
  ⟨fun h ↦ (closer_iff _).mp h.closer,Itinerary.records⟩

/-- The parameter here is c itself, with no preliminary change of sign. -/
public theorem closer_coverage {c : ℝ} (h : Closer (c:ℂ)) :
    Records (c:ℂ) ∧ SatelliteDoublings (c:ℂ) ∧ (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  have d := (closer_iff (-c)).mp (by simpa using h)
  simpa using And.intro d.records (And.intro d.satellites d.coverage)

public theorem unique_closer : ∃! c : ℝ, Closer (c:ℂ) := by
  obtain ⟨t,d⟩ := exists_itinerary
  refine ⟨-t,by simpa using (closer_iff t).mpr d,?_⟩
  intro y hy
  have a := (closer_iff (-y)).mp (by simpa using hy)
  linarith [a.unique d]

end
end MandelbrotArea.Periods.Doubling
