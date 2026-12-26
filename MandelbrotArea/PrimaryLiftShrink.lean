module

public import MandelbrotArea.PrimaryLiftMarked
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Contracting a supported map of the disk

Use the larger of the time and the radial scale. This keeps the input
to the original map in the closed support disk, while the identity on
its boundary gives the identity outside the shrinking support.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {r : ℝ}

/-- Alexander contraction relative to the origin and the outer annulus. -/
public theorem contract_unit (f : ℂ → ℂ) (p : 0 < r) (q : r < 1)
    (c : ContinuousOn f disk) (m : MapsTo f disk disk) (a : f 0 = 0)
    (b : ∀ z ∈ disk, f z = 0 → z = 0) (v : ∀ z ∈ disk, r ≤ ‖z‖ → f z = z) :
    ∃ F : I × ℂ → ℂ, ContinuousOn F (univ ×ˢ disk) ∧
      (∀ z ∈ disk, F (0,z) = z) ∧ (∀ z ∈ disk, F (1,z) = f z) ∧
      ∀ t, (∀ z ∈ disk, F (t,z) ∈ disk) ∧ F (t,0) = 0 ∧
        (∀ z ∈ disk, F (t,z) = 0 → z = 0) ∧
        ∀ z ∈ disk, r ≤ ‖z‖ → F (t,z) = z := by
  let L := fun w : I × ℂ ↦ max w.1.val (‖w.2‖ / r)
  let Z := fun w : I × ℂ ↦ w.2 / (L w : ℂ)
  let F := fun w ↦ (L w : ℂ) * f (Z w)
  have lc : Continuous L := (continuous_subtype_val.comp continuous_fst).max
    (continuous_snd.norm.div_const r)
  have nn (w : I × ℂ) : 0 ≤ L w := w.1.property.1.trans (le_max_left _ _)
  have pos (w : I × ℂ) (ne : w.2 ≠ 0) : 0 < L w :=
    (div_pos (norm_pos_iff.mpr ne) p).trans_le (le_max_right _ _)
  have bound (w : I × ℂ) : Z w ∈ disk := by
    unfold Z
    rw [disk, mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (nn w)]
    refine lt_of_le_of_lt ?_ q
    rcases (nn w).eq_or_lt with z | l
    · rw [← z, div_zero]
      exact p.le
    rw [div_le_iff₀ l, mul_comm]
    exact (div_le_iff₀ p).mp (le_max_right _ _)
  have image (w : I × ℂ) : ‖f (Z w)‖ < 1 := mem_ball_zero_iff.mp (m (bound w))
  have co : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases z : L w = 0
    · have e : F w = 0 := by simp [F, z]
      rw [ContinuousAt, e]
      have lim := lc.tendsto w
      rw [z] at lim
      refine squeeze_zero_norm (fun y ↦ ?_) lim
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nn y)]
      exact mul_le_of_le_one_right (nn y) (image y).le
    have ls := (Complex.continuous_ofReal.comp lc).continuousAt (x := w)
    have cs : ContinuousAt Z w :=
      continuous_snd.continuousAt.div ls (Complex.ofReal_ne_zero.mpr z)
    have cf := c.continuousAt ((show IsOpen disk from isOpen_ball).mem_nhds (bound w))
    exact ls.mul (cf.comp cs)
  have zero (t : I) : F (t,0) = 0 := by simp [F, Z, a]
  have fixed (t : I) (z : ℂ) (lt : t.val ≤ ‖z‖ / r) : F (t,z) = z := by
    by_cases n : z = 0
    · rw [n, zero]
    have lp : 0 < L (t,z) := pos (t,z) n
    have eq : ‖Z (t,z)‖ = r := by
      unfold Z
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg lp.le, div_eq_iff lp.ne']
      change ‖z‖ = r * L (t,z)
      rw [show L (t,z) = ‖z‖ / r from max_eq_right lt, mul_div_cancel₀ _ p.ne']
    unfold F
    rw [v _ (bound (t,z)) eq.ge]
    unfold Z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr lp.ne')]
  have outer (t : I) (z : ℂ) (h : r ≤ ‖z‖) : F (t,z) = z :=
    fixed t z (t.property.2.trans ((one_le_div p).mpr h))
  refine ⟨F, co.continuousOn, fun z _ ↦ fixed 0 z (div_nonneg (norm_nonneg z) p.le), ?_,
    fun t ↦ ⟨?_, zero t, ?_, fun z _ ↦ outer t z⟩⟩
  · intro z hz
    rcases le_total r ‖z‖ with h | h
    · exact (outer 1 z h).trans (v _ hz h).symm
    have eq : L (1,z) = 1 := max_eq_left ((div_le_iff₀ p).mpr (by simpa using h))
    simp [F, Z, eq]
  · intro z hz
    rcases le_total r ‖z‖ with h | h
    · rwa [outer t z h]
    have l : L (t,z) ≤ 1 := max_le t.property.2 ((div_le_iff₀ p).mpr (by simpa using h))
    unfold F
    rw [disk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nn _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt (image _)
  · intro z _ eq
    by_contra nz
    have lp := Complex.ofReal_ne_zero.mpr (pos (t,z) nz).ne'
    exact div_ne_zero nz lp (b _ (bound (t,z)) ((mul_eq_zero.mp eq).resolve_left lp))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
