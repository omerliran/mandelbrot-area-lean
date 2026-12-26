module

public import MandelbrotArea.PrimaryLiftMarked

/-!
# Clearing a compact subdisk by a radial homotopy

At time t expand radii below tr toward tr. For radii smaller than δ
use a common expansion factor to keep the homotopy continuous at zero.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- This deformation never moves an outer point and has a unique
preimage of zero at every time. At time one all points of modulus at
least δ miss the open disk of radius r. -/
public lemma clear_unit (p : 0 < r) (q : r < 1) (d : 0 < δ) :
    ∃ F : I × ℂ → ℂ, Continuous F ∧ (∀ z, F (0,z) = z) ∧
      (∀ z, δ ≤ ‖z‖ → r ≤ ‖F (1,z)‖) ∧
      ∀ t, (∀ z ∈ disk, F (t,z) ∈ disk) ∧ F (t,0) = 0 ∧
        (∀ z, F (t,z) = 0 → z = 0) ∧ ∀ z, r ≤ ‖z‖ → F (t,z) = z := by
  let A (w : I × ℂ) := max 1 (w.1.val * r / max δ ‖w.2‖)
  let F (w : I × ℂ) := (A w : ℂ) * w.2
  have pos (z : ℂ) : 0 < max δ ‖z‖ := d.trans_le (le_max_left _ _)
  have a (w : I × ℂ) : 0 < A w := one_pos.trans_le (le_max_left _ _)
  have co : Continuous A := continuous_const.max
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div
      (continuous_const.max continuous_snd.norm) (fun w ↦ (pos w.2).ne'))
  have size (t : I) (z : ℂ) :
      ‖F (t,z)‖ = max ‖z‖ (t.val * r / max δ ‖z‖ * ‖z‖) := by
    rw [show F (t,z) = (A (t,z) : ℂ) * z from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (a _).le]
    exact (max_mul_of_nonneg _ _ (norm_nonneg z)).trans (by rw [one_mul])
  refine ⟨F,(Complex.continuous_ofReal.comp co).mul continuous_snd,?_,?_,
    fun t ↦ ⟨?_,by simp [F],?_,?_⟩⟩
  · intro z
    simp [F,A]
  · intro z hz
    rw [size,max_eq_right hz,div_mul_cancel₀ _ (d.trans_le hz).ne']
    exact le_max_of_le_right (by simp)
  · intro z hz
    rw [disk,mem_ball_zero_iff,size]
    refine max_lt (mem_ball_zero_iff.mp hz) ?_
    have nn := div_nonneg (mul_nonneg t.property.1 p.le) (pos z).le
    calc
      _ ≤ t.val * r / max δ ‖z‖ * max δ ‖z‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) nn
      _ = t.val * r := div_mul_cancel₀ _ (pos z).ne'
      _ < 1 := (mul_le_of_le_one_left p.le t.property.2).trans_lt q
  · intro z e
    exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr (a (t,z)).ne')
  intro z hz
  have h : A (t,z) = 1 := max_eq_left ((div_le_one (pos z)).mpr
    ((mul_le_of_le_one_left p.le t.property.2).trans (hz.trans (le_max_right _ _))))
  simp [F,h]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
