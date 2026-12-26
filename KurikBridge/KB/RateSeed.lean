module

public import KB.RatePush
public import MLC.Thurston

/-!
# A finite seed with a conserved nonzero pairing

The rational differential has residues c − x₂, x₂ and −c at the first
three critical marks. Its pairing is exactly −c². The three-pole estimate
from the Thurston argument supplies absolute integrability.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Classical ENNReal

namespace MandelbrotArea.Kurik.Rate

def seed (c : ℂ) (z : ℂ) : ℂ :=
  (c * x c 2) * ((c - x c 2) / ((z - 0) * (z - c) * (z - x c 2)))

theorem measurable_seed (c : ℂ) : Measurable (seed c) := by
  unfold seed
  fun_prop

variable {c : ℂ}

theorem witness_seed (c : ℂ) : Witness c 3 (-(c^2)) (seed c) := by
  refine ⟨![c - x c 2, x c 2, -c], ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    change (c - x c 2) + x c 2 + -c = _
    ring
  · rw [Fin.sum_univ_three]
    change (c - x c 2) * x c 0 + x c 2 * x c 1 + -c * x c 2 = _
    rw [x_zero, x_one]
    ring
  · rw [Fin.sum_univ_three]
    change (c - x c 2) * v c 0 + x c 2 * v c 1 + -c * v c 2 = _
    rw [show (2 : ℕ) = 1 + 1 from rfl, v_succ c 1, x_succ c 1, x_one, v_zero, v_one]
    ring
  · intro z hz
    have h0 : z - 0 ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨0, h.symm⟩)
    have h1 : z - c ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨1, (x_one c).trans h.symm⟩)
    have h2 : z - x c 2 ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨2, h.symm⟩)
    rw [kernel, Fin.sum_univ_three]
    change seed c z =
      (c - x c 2) / (z - x c 0) + x c 2 / (z - x c 1) + -c / (z - x c 2)
    rw [seed, x_zero, x_one]
    field_simp
    ring

theorem integrable_seed (hne : c ≠ 0) (h2 : x c 2 ≠ 0) : Integrable (seed c) := by
  have h : c ≠ x c 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, x_succ, x_one]
    exact fun he => hne (sq_eq_zero_iff.mp (by linear_combination -he))
  obtain ⟨C, _, B⟩ := MLC.Thurston.three_pole_bound
  have ht : Integrable (fun z : ℂ => (c - x c 2) / ((z - 0) * (z - c) * (z - x c 2))) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [norm_div, norm_mul]
    exact (B 0 c (x c 2) hne.symm h h2.symm).trans_lt ENNReal.ofReal_lt_top
  exact ht.const_mul _

theorem seed_preserves_pairing (hne : ∀ i : ℕ, 0 < i → x c i ≠ 0) (t : ℕ) :
    Witness c (3 + t) (-(c^2)) ((MLC.Quad.push c)^[t] (seed c)) :=
  (witness_seed c).iterate (by decide) hne t

end MandelbrotArea.Kurik.Rate
