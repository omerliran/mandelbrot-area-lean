module

public import MandelbrotArea.MarkedZero
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# A compact domain separating exact periods

At an exact marking every divided difference between that point and
another point in its orbit equals one. At a shorter period, a diagonal
divided difference equals the multiplier. The half-distance test makes
every exact attracting solution an interior point of the compact domain.
-/

open Function Filter Set Metric
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def separation (n i : ℕ) (x : ℂ × ℂ) :=
  ‖secant x.1 x.2 (point x.1 x.2 i) (n+1) - 1‖

@[expose] public def slack (n : ℕ) (x : ℂ × ℂ) := ‖mulAt x.1 x.2 (n+1) - 1‖ / 2

@[expose] public def markDomain (n : ℕ) : Set (ℂ × ℂ) :=
  closedBall 0 4 ∩ ⋂ i ∈ Ioo 0 (n+1), {x | separation n i x ≤ slack n x}

@[expose] public def targetDisk : Set (ℂ × ℂ) := {x | x.1 = 0 ∧ ‖x.2‖ < 1}

private lemma csep (n i : ℕ) : Continuous (separation n i) := by
  have h : Continuous (fun x : ℂ × ℂ ↦ point x.1 x.2 i) := by
    simpa only [point,(state _ _ _).1] using (continuous_orbit i).fst
  exact (((continuous_secant (n+1)).comp
    (continuous_fst.prodMk (continuous_snd.prodMk h))).sub continuous_const).norm

private lemma cslack (n : ℕ) : Continuous (slack n) :=
  ((continuous_orbit (n+1)).snd.sub continuous_const).norm.div_const _

public theorem domain_compact (n : ℕ) : IsCompact (markDomain n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_biInter fun i _ ↦
    isClosed_le (csep n i) (cslack n))

variable {n : ℕ} {c p : ℂ}

public lemma in_target : cycleSystem n (c,p) ∈ targetDisk ↔ Attracts c p (n+1) := by
  change ((orbit c p (n+1)).1 - p = 0 ∧ ‖(orbit c p (n+1)).2‖ < 1) ↔ _
  rw [sub_eq_zero]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨Nat.succ_pos _,(state _ _ _).1.symm.trans e,_,(state _ _ _).2,h⟩
  · intro a
    exact ⟨(state _ _ _).1.trans a.fix,mulAt_small a⟩

private lemma slack_pos (a : Attracts c p (n+1)) : 0 < slack n (c,p) := by
  have h : mulAt c p (n+1) ≠ 1 := fun e ↦ by
    have l := mulAt_small a
    rw [e,norm_one] at l
    exact lt_irrefl _ l
  exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))

public theorem exact_of_domain (a : Attracts c p (n+1)) (d : (c,p) ∈ markDomain n) :
    ExactMark c p (n+1) := by
  refine ⟨a.fix,fun i hp hi e ↦ ?_⟩
  have t : separation n i (c,p) ≤ slack n (c,p) := mem_iInter₂.mp d.2 i ⟨hp,hi⟩
  have s : separation n i (c,p) = 2*slack n (c,p) := by
    simp [separation,e,secant_diag,slack,mulAt]
    ring
  linarith [slack_pos a]

private lemma sep_zero (h : ExactMark c p (n+1)) {i : ℕ} (hi : i ∈ Ioo 0 (n+1)) :
    separation n i (c,p) = 0 := by
  have f : (quad c)^[n+1] (point c p i) = point c p i := by
    unfold point
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,show (quad c)^[n+1] p = p from h.1]
  have t : (orbit c p (n+1)).1 - (orbit c (point c p i) (n+1)).1 =
      secant c p (point c p i) (n+1) * (p-point c p i) := by
    generalize point c p i = y
    generalize n+1 = j
    induction j with
    | zero => simp [orbit,secant]
    | succ k ih =>
      simp only [orbit,secant,quad]
      rw [mul_assoc,← ih]
      ring
  rw [(state _ _ _).1,(state _ _ _).1, f,show (quad c)^[n+1] p = p from h.1] at t
  have u : secant c p (point c p i) (n+1) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm (h.2 i hi.1 hi.2))) (t.symm.trans (one_mul _).symm)
  simp [separation,u]

public theorem domain_interior (a : Attracts c p (n+1)) (h : ExactMark c p (n+1)) :
    (c,p) ∈ interior (markDomain n) := by
  have sm : ‖p‖ < 3 := by
    obtain ⟨d,hd,away⟩ := cycle_separated a 0 a.pos
    by_contra! e
    have u := away p ⟨0,e⟩
    exact hd.not_ge (by simpa using u)
  have t : ‖c‖ ≤ 2 := critical_bound a.mem 0
  have inb : (c,p) ∈ ball (0:ℂ × ℂ) 4 := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    constructor <;> linarith
  have steps : ∀ᶠ x in 𝓝 (c,p), ∀ i ∈ Ioo 0 (n+1), separation n i x < slack n x := by
    rw [eventually_all_finite (finite_Ioo _ _)]
    intro i hi
    exact (isOpen_lt (csep n i) (cslack n)).eventually_mem
      (show separation n i (c,p) < slack n (c,p) by rw [sep_zero h hi]; exact slack_pos a)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [isOpen_ball.eventually_mem inb,steps] with x hx l
  exact ⟨ball_subset_closedBall hx, mem_iInter₂.mpr fun i hi ↦ (l i hi).le⟩

end
end MandelbrotArea.Periods
