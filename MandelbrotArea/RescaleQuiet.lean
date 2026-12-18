module

public import MandelbrotArea.RescaleRecord
public import MandelbrotArea.RescaleSparse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Vanishing gains on every fixed-length block after a derivative record
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

/-- Before every sufficiently late gain at bounded derivative there is
a derivative smaller by a prescribed factor, at least m steps earlier. -/
public theorem past (s : c ∈ exceptional) (d : ¬Ample c)
    (a : 0 < A) (p : 0 < δ) (k : 1 ≤ K) (m : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      ∃ i, i+m < n ∧ K*‖dyn c i‖ < ‖dyn c n‖ := by
  have f : ∀ᶠ B : ℝ in atTop, ∀ t ∈ Finset.range m, 2 < B*‖critical t c‖ := by
    apply (Finset.eventually_all _).mpr
    intro t _
    exact (eventually_gt_atTop (2/‖critical t c‖)).mono fun _ w ↦
      (div_lt_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s.2 t))).mp w
  obtain ⟨B,t,e⟩ := (f.and (eventually_ge_atTop K)).exists
  have u := k.trans e
  filter_upwards [acceleration s d a p u] with n h
  intro y z
  obtain ⟨i,j,l,g,r⟩ := h y z
  have b : 1 ≤ 10^126*B^2 ∧ B ≤ 10^126*B^2 := by constructor <;> nlinarith only [u]
  have q : m ≤ gap i j := by
    by_contra! w
    exact (t _ (Finset.mem_range.mpr w)).not_ge
      ((mul_le_mul_of_nonneg_right b.2 (norm_nonneg _)).trans
        (g.step.small.trans (critical_bound s.1 j)))
  have x : ‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) b.1).trans g.step.expand
  refine ⟨i+1,?_,(mul_le_mul e x (norm_nonneg _) (zero_le_one.trans u)).trans_lt r⟩
  have := g.step.stop
  have := g.step.lt
  unfold gap at q
  omega

/-- All gains on each fixed-length block starting at a record for the
spatial derivative tend to zero in the absence of coverage. -/
public theorem quiet (s : c ∈ exceptional) (d : ¬Ample c)
    (a : 1 ≤ A) (p : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, Low c A n → ∀ h ≤ m, gain c (n+h) < δ := by
  have u : 1 ≤ 4^m*A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) a
  obtain ⟨N,t⟩ := eventually_atTop.mp (past s d
    (by have := one_pos.trans_le a; positivity : 0 < 4^(m+1)*A) p u m)
  filter_upwards [eventually_ge_atTop N] with n b
  intro v h w
  by_contra! y
  have r := dyn_bound s.1 n (h+1)
  rw [show h+1+n = n+h+1 by omega] at r
  obtain ⟨i,z,k⟩ := t (n+h) (by omega) (r.trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ w)) v.bounded
      (norm_nonneg _) (by positivity))) y
  have x := dyn_bound s.1 n h
  rw [Nat.add_comm h n] at x
  rw [mul_assoc] at k
  exact k.not_ge (x.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) w)
    (v i (by omega)) (norm_nonneg _) (by positivity)))

public theorem block_coverage (s : c ∈ exceptional) (a : 1 ≤ A) (p : 0 < δ) (m : ℕ)
    (u : ∃ᶠ n in atTop, Low c A n ∧ ∃ h ≤ m, δ ≤ gain c (n+h)) : Ample c := by
  by_contra d
  obtain ⟨_,⟨x,h,y,z⟩,t⟩ := (u.and_eventually (quiet s d a p m)).exists
  exact z.not_gt (t x h y)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
