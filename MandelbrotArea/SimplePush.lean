module

public import MandelbrotArea.SimpleTurns
public import MandelbrotArea.SimpleCocycle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Compactness from the common multiple of the two return periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
namespace Fan

variable {g χ M H : ℂ → ℂ} {S C U V : Set ℂ} {a z w l L : ℂ} {r k n N : ℕ}

private lemma increments {T : Set ℂ} {p : ℕ} (gt : Tendsto g (𝓝 a) (𝓝 a))
    (d : MapsTo g T T) (ln : l ≠ 0) (o : χ a = 0)
    (conj : ∀ᶠ z in 𝓝 a, χ (g z) = l * χ z)
    (step : ∀ᶠ z in 𝓝 a, z ∈ T → z ≠ a → M (g^[p] z) = M z + p * L)
    (n : ℕ) :
    ∀ᶠ z in 𝓝 a, z ∈ T → χ z ≠ 0 → M (g^[n*p] z) = M z + (n*p:ℕ) * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(gt.iterate (n*p)).eventually step,
      chart_power gt conj (n*p)] with z b h e
    intro m j
    have a' : g^[n*p] z ≠ a := by
      intro eq
      rw [eq,o] at e
      exact mul_ne_zero (pow_ne_zero _ ln) j e.symm
    rw [Nat.succ_mul,add_comm,iterate_add_apply,h (d.iterate (n*p) m) a',b m j]
    push_cast
    ring

/-- A common multiple of the ray and tile periods acts trivially on
the quotient, while increasing the coordinate radius. -/
public lemma outward {T : Set ℂ} {p : ℕ}
    (rp : 0 < r) (pp : 0 < p) (el : Complex.exp L = l)
    (rep : 1 < ‖l‖) (gt : Tendsto g (𝓝 a) (𝓝 a))
    (d : MapsTo g T T) (o : χ a = 0) (conj : ∀ᶠ z in 𝓝 a, χ (g z) = l * χ z)
    (step : ∀ᶠ z in 𝓝 a, z ∈ T → z ≠ a → M (g^[p] z) = M z + p * L)
    (sub : S ⊆ T) (ret : MapsTo (g^[r]) S S) (u : U ∈ 𝓝 a)
    (nz : ∀ z ∈ (S ∩ U) \ {a}, χ z ≠ 0) :
    ∀ᶠ z in 𝓝 a, z ∈ (S ∩ U) \ {a} → ∃ w ∈ S ∩ U, ‖χ z‖ < ‖χ w‖ ∧
      Complex.exp (pitch r L * M w) = Complex.exp (pitch r L * M z) := by
  have ln := norm_pos_iff.mp (zero_lt_one.trans rep)
  have L0 : L ≠ 0 := by
    intro y
    rw [← el,y,Complex.exp_zero,norm_one] at rep
    exact rep.false
  filter_upwards [(gt.iterate (r*p)).eventually (eventually_mem_set.mpr u),
    increments gt d ln o conj step r,chart_power gt conj (r*p)] with z v i e
  intro m
  have s : g^[r*p] z ∈ S := by
    rw [iterate_mul]
    exact ret.iterate p m.1.1
  refine ⟨_,⟨s,v⟩,?_,?_⟩
  · rw [e,norm_mul,norm_pow]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr (nz z m))
      (one_lt_pow₀ rep (mul_pos rp pp).ne')
  · rw [i (sub m.1.1) (nz z m)]
    exact full_turn rp L0 _ _

end Fan

end
end MandelbrotArea.Periods.Renorm.Coverage
