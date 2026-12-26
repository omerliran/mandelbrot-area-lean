module

public import MandelbrotArea.CenterGapPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A sparse chart for two periods of critical values

One index suffices for both the radius and the height of an access path.
The search radius and separation in normalized coordinates can be fixed
before choosing the period, marked points or scales.
-/

open Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- Among p separated charts and at most 2p marks, one normalized disk
of radius K contains fewer than M mutually separated marks. -/
public theorem packing {η K : ℝ} (a : 0 < η) (b : η ≤ 1) (h : 0 ≤ K) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ p : ℕ, 0 < p → ∀ (x : ℕ → ℂ) (r : ℕ → ℝ) (T : Finset ℂ),
      T.card ≤ 2*p → (∀ i < p, 0 < r i) →
      (∀ i < p, ∀ j < p, i ≠ j → r i ≤ dist (x i) (x j)) →
      ∃ k < p, ¬ ∃ t : Fin M → ℂ, (∀ i, t i ∈ T) ∧
        (∀ i, ‖(t i-x k)/(r k:ℂ)‖ ≤ K) ∧
        ∀ i j, i ≠ j → η/(10*(M:ℝ)) ≤
          dist ((t i-x k)/(r k:ℂ)) ((t j-x k)/(r k:ℂ)) := by
  obtain ⟨M,two,pack⟩ := CenterGap.packing_family (ι:=ℕ) a b h
  refine ⟨M,two,?_⟩
  intro p hp x r T size pos sep
  by_contra! all
  refine pack (Finset.range p) T x r ⟨0,Finset.mem_range.mpr hp⟩
    (by rwa [Finset.card_range]) (fun i hi ↦ pos i (Finset.mem_range.mp hi)) ?_ ?_
  · intro i hi j hj ne
    have u := Finset.mem_range.mp hi
    linarith only [pos i u,sep i u j (Finset.mem_range.mp hj) ne]
  intro k hk
  have pk := pos k (Finset.mem_range.mp hk)
  obtain ⟨t,mem,bound,apart⟩ := all k (Finset.mem_range.mp hk)
  refine ⟨t,mem,?_,?_⟩
  · intro i
    have e := bound i
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg pk.le,
      ← dist_eq_norm,div_le_iff₀ pk] at e
  intro i j ne
  have e := apart i j ne
  rwa [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
    Real.norm_of_nonneg pk.le,← dist_eq_norm,le_div_iff₀ pk] at e

end
end MandelbrotArea.Periods.Stationary
