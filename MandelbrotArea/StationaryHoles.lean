module

public import MandelbrotArea.StationaryPoles
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trimming a target with only one annulus of preimage excess
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t u ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}

private lemma enclosing (c : ℂ) (k : IsCompact K) :
    ∃ S : ℝ, K ⊆ closedBall (0:ℂ) S ∧ quad c ⁻¹' closedBall (0:ℂ) S ⊆ closedBall (0:ℂ) S := by
  obtain ⟨r,v⟩ := k.isBounded.subset_ball 0
  let S := max r (‖c‖ + 2)
  have h : ‖c‖ + 2 ≤ S := le_max_right _ _
  refine ⟨S,v.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))),?_⟩
  intro x u
  have m := mem_closedBall_zero_iff.mp (show quad c x ∈ closedBall (0:ℂ) S from u)
  have a := norm_sub_le (quad c x) c
  rw [quad,add_sub_cancel_right,norm_pow] at a
  rw [mem_closedBall_zero_iff]
  by_contra! l
  unfold quad at m
  nlinarith [norm_nonneg c,sq_nonneg (‖x‖-1)]

private lemma image_estimate (c x a : ℂ) :
    dist (quad c x) (quad c a) ≤ (2*‖a‖ + dist x a) * dist x a := by
  rw [dist_eq_norm,dist_eq_norm,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have k := norm_add_le (a+a) (x-a)
  rw [show a+a+(x-a) = x+a by ring] at k
  linarith [norm_add_le a a]

/-- Remove disks on derivative scales slightly larger than the linear
image scales. Only the last disk can contribute to the preimage excess.
The inner radius at that disk differs by the square of the multiplier
modulus. The disk sizes can depend on the entire marked orbit. -/
public theorem holes (e : ExactMark c z (n+1)) (h : 1 < ‖mulAt c z (n+1)‖)
    (k : IsCompact K) (avoids : ∀ i < n+1, point c z i ∉ K) (R : ℝ) (hp : 0 < R) :
    ∃ T : Set ℂ, ∃ a : ℝ, 0 < a ∧ a * ‖mulAt c z (n+1)‖^2 < R ∧
      K ⊆ T ∧ IsCompact T ∧ IsCompact (quad c ⁻¹' T) ∧
      (∀ i < n+1, point c z i ∉ T) ∧ (∀ i < n+1, point c z i ∉ quad c ⁻¹' T) ∧
      quad c ⁻¹' T \ T ⊆ ball (point c z n) (a * ‖mulAt c z (n+1)‖^2) \ ball (point c z n) a := by
  obtain ⟨S,m,pre⟩ := enclosing c k
  obtain ⟨r,first,pos,slack,last⟩ := scales h
  let M := ‖mulAt c z (n+1)‖
  have mp : 0 < M := one_pos.trans h
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ Finset.range (n+1),
      (2*‖point c z i‖+t*r i)*r i < r (i+1) ∧
        ball (point c z i) (t*r i) ⊆ Kᶜ := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have l := Finset.mem_range.mp hi
    obtain ⟨u,p,d⟩ := isOpen_iff.mp k.isClosed.isOpen_compl _ (avoids i l)
    have g : ContinuousAt (fun t : ℝ ↦ (2*‖point c z i‖+t*r i)*r i) 0 := by fun_prop
    have f : ContinuousAt (fun t : ℝ ↦ t*r i) 0 := by fun_prop
    filter_upwards [g.eventually (gt_mem_nhds (show (2*‖point c z i‖+0*r i)*r i < r (i+1)
      by simpa using slack i l)),f.eventually (gt_mem_nhds (show 0*r i < u by simpa using p))]
      with t v w
    exact ⟨v,(ball_subset_ball (le_of_lt w)).trans d⟩
  have small : ∀ᶠ t : ℝ in 𝓝 0, t*r n < R :=
    (show ContinuousAt (fun t : ℝ ↦ t*r n) 0 by fun_prop).eventually
      (gt_mem_nhds (show 0*r n < R by simpa using hp))
  have above : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,tp,st,g⟩ := (above.and ((small.and good).filter_mono nhdsWithin_le_nhds)).exists
  let T := closedBall (0:ℂ) S ∩ ⋂ i < n+1, (ball (point c z i) (t*r i))ᶜ
  have mem (x : ℂ) : x ∈ T ↔ x ∈ closedBall (0:ℂ) S ∧
      ∀ i < n+1, t*r i ≤ dist x (point c z i) := by
    simp only [T,mem_inter_iff,mem_iInter,mem_compl_iff,mem_ball,not_lt]
  have compact : IsCompact T := (isCompact_closedBall 0 S).inter_right
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isOpen_ball.isClosed_compl)
  have sub (x) (hx : x ∈ quad c ⁻¹' T) : x ∈ closedBall (0:ℂ) S := pre ((mem _).mp hx).1
  have outside (i) (l : i < n+1) : point c z i ∉ T := by
    intro u
    have d := ((mem _).mp u).2 i l
    rw [dist_self] at d
    exact (mul_pos tp (pos _ l.le)).not_ge d
  let a := t*r n / M^2
  have ap : 0 < a := div_pos (mul_pos tp (pos n (Nat.le_succ n))) (sq_pos_of_pos mp)
  have eq : a*M^2 = t*r n := div_mul_cancel₀ _ (pow_ne_zero _ mp.ne')
  refine ⟨T,a,ap,eq.trans_lt st,?_,compact,?_,outside,?_,?_⟩
  · intro x hx
    refine (mem x).mpr ⟨m hx,?_⟩
    intro i hi
    exact not_lt.mp fun w ↦ (g i (Finset.mem_range.mpr hi)).2 (mem_ball.mpr w) hx
  · exact isCompact_iff_isClosed_bounded.mpr
      ⟨compact.isClosed.preimage (continuous_iff_continuousAt.mpr fun x ↦
        (quad_deriv c x).continuousAt),isBounded_closedBall.subset fun x hx ↦ sub x hx⟩
  · intro i hi f
    have l : point c z (i+1) ∈ T := by rw [point_step]; exact f
    rcases (show i+1 ≤ n+1 from hi).eq_or_lt with u|u
    · rw [show i+1 = n+1 by omega,e.1] at l
      exact outside 0 (Nat.succ_pos _) l
    · exact outside _ u l
  intro x hx
  obtain ⟨i,hi,d⟩ : ∃ i < n+1, dist x (point c z i) < t*r i := by
    by_contra! v
    exact hx.2 ((mem x).mpr ⟨sub x hx.1,v⟩)
  have step (j : ℕ) (l : j < n+1) {b : ℝ} (b0 : 0 < b) (b1 : b ≤ t)
      (w : dist x (point c z j) < b*r j) :
      dist (quad c x) (point c z (j+1)) < b*r (j+1) := by
    rw [point_step]
    have rj := pos _ l.le
    have u := w.trans_le (mul_le_mul_of_nonneg_right b1 rj.le)
    refine (image_estimate _ _ _).trans_lt ?_
    calc
      _ ≤ (2*‖point c z j‖+t*r j) * (b*r j) :=
        mul_le_mul (by linarith) w.le dist_nonneg (by positivity)
      _ = b*((2*‖point c z j‖+t*r j)*r j) := by ring
      _ < _ := mul_lt_mul_of_pos_left (g j (Finset.mem_range.mpr l)).1 b0
  have lo := ((mem _).mp hx.1).2
  have f : i = n := by
    by_contra u
    exact (step i hi tp le_rfl d).not_ge (lo _ (by omega))
  subst i
  refine ⟨mem_ball.mpr (d.trans_eq eq.symm),?_⟩
  intro v
  have b1 : t / M^2 ≤ t := div_le_self tp.le (one_le_pow₀ h.le)
  have w := step n hi (div_pos tp (sq_pos_of_pos mp)) b1 (by
    rw [div_mul_eq_mul_div]
    exact mem_ball.mp v)
  rw [e.1] at w
  have d0 := lo 0 (Nat.succ_pos _)
  rw [first,mul_one] at d0
  have u : t/M^2*r (n+1) < t := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos mp)]
    exact mul_lt_mul_of_pos_left last tp
  exact (w.trans u).not_ge d0

end
end MandelbrotArea.Periods.Stationary
