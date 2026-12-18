module

public import MandelbrotArea.CenterPotential
public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting centers at a distance scaled by the component area
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterPotential
noncomputable section


variable {c : ℂ} {β r δ K : ℝ} {U : ↑components}

variable {θ : ℝ} {s : Finset ↑components}

public lemma contribution (p : 0 < θ) (k : 0 < K) (a : s.Nonempty)
    (t : ∀ U ∈ s, reach c U ≤ K*(s.card:ℝ)^θ) :
    (1+K)^(-θ⁻¹) ≤ ∑ U ∈ s, (1+reach c U)^(-θ⁻¹) := by
  have d : (1:ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr a
  have v : (0:ℝ) < s.card := zero_lt_one.trans_le d
  have w := Real.one_le_rpow d p.le
  have e (U) (m : U ∈ s) :
      ((1+K)*(s.card:ℝ)^θ)^(-θ⁻¹) ≤ (1+reach c U)^(-θ⁻¹) :=
    Real.rpow_le_rpow_of_nonpos (by have := nonneg c U; positivity)
      (by linarith only [w,t U m]) (by simp [p.le])
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum e)
  rw [Finset.sum_const,nsmul_eq_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (Real.rpow_nonneg v.le _),Real.rpow_rpow_inv v.le p.ne']
  field_simp

/-- The finite exceptional set can be chosen uniformly over all finite collections. -/
public lemma scarce (p : 0 < θ) (k : 0 < K)
    (b : Summable (fun U : ↑components ↦ (1+reach c U)^(-θ⁻¹))) :
    ∃ n : ℕ, ∀ s : Finset ↑components, s.Nonempty →
      (∀ U ∈ s, n < period U) →
      ¬ (∀ U ∈ s, reach c U ≤ K*(s.card:ℝ)^θ) := by
  obtain ⟨I,t⟩ := summable_iff_vanishing_norm.mp b ((1+K)^(-θ⁻¹)) (by positivity)
  refine ⟨I.sup period,fun s a g h ↦ ?_⟩
  have l : Disjoint s I := Finset.disjoint_left.mpr fun U u i ↦
    (g U u).not_ge (Finset.le_sup i)
  exact (t s l).not_ge ((contribution p k a h).trans (le_abs_self _))

public theorem scarce_ae (p : 0 < θ) (q : θ < 1/2) :
    ∀ᵐ c : ℂ ∂volume, ∀ K : ℝ, 0 < K → ∃ n : ℕ, ∀ s : Finset ↑components, s.Nonempty →
      (∀ U ∈ s, n < period U) →
      ¬ (∀ U ∈ s, reach c U ≤ K*(s.card:ℝ)^θ) := by
  have v : 2 < θ⁻¹ := by
    rw [← one_div,lt_div_iff₀ p]
    linarith
  filter_upwards [summable v] with c b K k
  exact scarce p k b

end
end MandelbrotArea.Periods.CenterPotential
