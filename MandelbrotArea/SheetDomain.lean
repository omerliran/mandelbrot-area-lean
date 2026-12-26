module

public import MandelbrotArea.CoverDomain
import MandelbrotArea.QuotientCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact markings in the compact domain away from multiplier one

The divided differences separate the periods independently of the
multiplier modulus. A multiplier of modulus less than two already
forces the marked cycle into the interior of the product ball.
-/

open Function Filter Set Metric
open scoped Topology

namespace MandelbrotArea.Periods.Sheets
noncomputable section

variable {n : ℕ} {c z : ℂ}

/-- A shorter return would give a diagonal secant equal to the multiplier. -/
public lemma exact_of_mark (h : point c z (n+1) = z) (ne : mulAt c z (n+1) ≠ 1)
    (d : (c,z) ∈ markDomain n) : ExactMark c z (n+1) := by
  refine ⟨h,fun i hi l e ↦ ?_⟩
  have t : separation n i (c,z) ≤ slack n (c,z) := mem_iInter₂.mp d.2 i ⟨hi,l⟩
  simp only [separation,e,secant_diag,slack,mulAt] at t
  exact (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge t

private lemma small_point (b : ‖mulAt c z (n+1)‖ < 2) :
    ∃ i : ℕ, ‖point c z i‖ < 1 := by
  by_contra! far
  have step (i : ℕ) : 2 ≤ ‖2 * point c z i‖ := by
    rw [norm_mul,Complex.norm_two]
    exact le_mul_of_one_le_right (by norm_num) (far i)
  have lower (i : ℕ) : 1 ≤ ‖mulAt c z i‖ := by
    induction i with
    | zero => exact norm_one.symm.le
    | succ i ih =>
      rw [mulAt_step,norm_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_two.trans (step i)) ih
  rw [mulAt_step,norm_mul] at b
  exact b.not_ge ((step n).trans (le_mul_of_one_le_right (norm_nonneg _) (lower n)))

private lemma bounds (h : IsPeriodicPt (quad c) (n+1) z)
    (b : c ∈ M ∨ ‖mulAt c z (n+1)‖ < 2) : ‖c‖ < 4 ∧ ‖z‖ < 4 := by
  rcases b with m|b
  · have t : ‖c‖ ≤ 2 := critical_bound m 0
    have u := NeutralCycle.bounded m (Nat.succ_pos _) h
    constructor <;> linarith
  obtain ⟨i,hi⟩ := small_point b
  obtain ⟨j,_,largest⟩ := (Finset.range (n+1)).exists_max_image (fun k ↦ ‖point c z k‖)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have cap (k : ℕ) : ‖point c z k‖ ≤ ‖point c z j‖ := by
    have t := largest (k%(n+1)) (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
    unfold point at t ⊢
    rwa [h.iterate_mod_apply] at t
  have param : ‖c‖ < ‖point c z j‖ + 1 := by
    calc
      _ = ‖point c z (i+1) - point c z i ^ 2‖ := by rw [point_step]; simp [quad]
      _ ≤ ‖point c z (i+1)‖ + ‖point c z i ^ 2‖ := norm_sub_le _ _
      _ < _ := by
        rw [norm_pow]
        exact add_lt_add_of_le_of_lt (cap _) (pow_lt_one₀ (norm_nonneg _) hi (by decide))
  have sq : ‖point c z j‖ ^ 2 ≤ ‖point c z j‖ + ‖c‖ := by
    calc
      _ = ‖point c z (j+1) - c‖ := by rw [point_step]; simp [quad,norm_pow]
      _ ≤ ‖point c z (j+1)‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_left (cap _) _
  have top : ‖point c z j‖ < 3 := by
    by_contra! t
    nlinarith only [param,sq,t]
  have start : ‖z‖ ≤ ‖point c z j‖ := cap 0
  constructor <;> linarith

private lemma separated (h : ExactMark c z (n+1)) {i : ℕ} (hi : i ∈ Ioo 0 (n+1)) :
    separation n i (c,z) = 0 := by
  have per : IsPeriodicPt (quad c) (n+1) z := h.1
  have t := NeutralCycle.divided c z (point c z i) (n+1)
  rw [show (quad c)^[n+1] z = z from per,
    show (quad c)^[n+1] (point c z i) = point c z i from per.apply_iterate i] at t
  have s : secant c z (point c z i) (n+1) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm (h.2 i hi.1 hi.2)))
      (t.symm.trans (one_mul _).symm)
  simp [separation,s]

/-- All the compact-domain inequalities are strict at these markings.
This applies both over an attracting component and over a disk of multipliers. -/
public lemma interior_mark (h : ExactMark c z (n+1)) (ne : mulAt c z (n+1) ≠ 1)
    (b : c ∈ M ∨ ‖mulAt c z (n+1)‖ < 2) : (c,z) ∈ interior (markDomain n) := by
  have inside : (c,z) ∈ ball (0:ℂ × ℂ) 4 := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact bounds h.1 b
  have pos : 0 < slack n (c,z) := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have cs : Continuous (slack n) :=
    ((continuous_orbit (n+1)).snd.sub continuous_const).norm.div_const _
  have steps : ∀ᶠ x in 𝓝 (c,z), ∀ i ∈ Ioo 0 (n+1), separation n i x < slack n x := by
    rw [eventually_all_finite (finite_Ioo _ _)]
    intro i hi
    have cm : Continuous (NeutralCycle.move i) :=
      continuous_iff_continuousAt.mpr fun x ↦ (NeutralCycle.an_move i x).continuousAt
    have cp : Continuous (separation n i) := (((continuous_secant (n+1)).comp
      (continuous_fst.prodMk (continuous_snd.prodMk cm))).sub continuous_const).norm
    exact (isOpen_lt cp cs).eventually_mem
      (show separation n i (c,z) < slack n (c,z) by rw [separated h hi]; exact pos)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [isOpen_ball.eventually_mem inside,steps] with x hx hs
  exact ⟨ball_subset_closedBall hx,mem_iInter₂.mpr fun i hi ↦ (hs i hi).le⟩

end
end MandelbrotArea.Periods.Sheets
