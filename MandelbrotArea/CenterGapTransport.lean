module

public import MandelbrotArea.DiskPullbacks
public import MandelbrotArea.DiskPropagation
public import MandelbrotArea.RescaleCircuitChains
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Propagation of a near-identity iterate

A local inverse and Koebe's quarter theorem bound the forward iterate
on a larger disk. Propagation by divided differences then gives a
uniform cost for each step along a set clear of the critical orbit.
-/

open Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open MandelbrotArea.Univalent Renorm Renorm.Visits.Rescaling.Span
variable {c x y z : ℂ} {D ε δ : ℝ} {n : ℕ}

namespace Transport

/-- The displacement is measured in units of the radius. -/
@[expose] public def Small (c : ℂ) (n : ℕ) (x : ℂ) (D ε : ℝ) : Prop :=
  ∀ z ∈ ball x D, dist ((quad c)^[n] z) z ≤ ε*D

public lemma Small.mono {η : ℝ} (h : Small c n x D η) (p : 0 < D) (u : η ≤ ε) :
    Small c n x D ε :=
  fun z hz ↦ (h z hz).trans (mul_le_mul_of_nonneg_right u p.le)

public lemma displacement (c : ℂ) (n : ℕ) (x : ℂ) (D : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ (quad c)^[n] z - z) (ball x D) :=
  fun z _ ↦ (iterate_entire c n z (mem_univ _)).sub analyticAt_id

public lemma Small.derivative (h : Small c n x D (1/2)) (p : 0 < D) :
    ‖mulAt c x n‖ ≤ 2 := by
  have a := CenterCount.slope_bound (displacement c n x D) p
    (A:=1/2*D) (fun z hz ↦ by rw [← dist_eq_norm]; exact h _ hz) (mem_ball_self p)
  rw [dslope_same,((state c x n).2.fun_sub (hasDerivAt_id' x)).deriv,
    show 2*(1/2*D)/D=1 by field_simp] at a
  change ‖mulAt c x n - 1‖ ≤ 1 at a
  have g := norm_sub_norm_le (mulAt c x n) 1
  rw [norm_one] at g
  linarith only [g,a]

/-- Pulling back a disk around the image of the center gives a coarse
bound for the forward iterate on a disk eight times as large. -/
public lemma Small.outer (h : Small c n x D (1/2)) (p : 0 < D)
    (a : Expansion.misses c x (128*D)) :
    ∀ z ∈ ball x (8*D), dist ((quad c)^[n] z) z ≤ 128*D := by
  have t := h x (mem_ball_self p)
  have u : Expansion.misses c ((quad c)^[n] x) (64*D) :=
    fun i e ↦ a i (ball_subset_ball' (by linarith only [t,p]) e)
  have q : 0 < 64*D := by positivity
  obtain ⟨g,v,b⟩ := Expansion.pullback q u (show (quad c)^[n] x = _ from rfl)
  have s := v.slope Charts.center_mem
  rw [b] at s
  have l : 8*D ≤ ‖deriv g 0‖/4 := by
    linarith only [s,mul_le_mul_of_nonneg_right (h.derivative p) (norm_nonneg (deriv g 0))]
  intro z hz
  have m := koebe_quarter v.ana v.inj
  rw [b] at m
  obtain ⟨w,hw,e⟩ := m (ball_subset_ball l hz)
  have r : dist ((quad c)^[n] z) ((quad c)^[n] x) < 64*D := by
    rw [← e,v.solves _ hw,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg q.le]
    exact mul_lt_of_lt_one_right q (mem_ball_zero_iff.mp hw)
  linarith only [r,t,mem_ball.mp hz,p,dist_triangle ((quad c)^[n] z) ((quad c)^[n] x) x,
    dist_triangle_right ((quad c)^[n] z) z x]

/-- An incoming tolerance depending only on the desired outgoing one
suffices for a step of at most one radius. -/
public lemma step (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c x y : ℂ} {n : ℕ} {D : ℝ}, 0 < D →
      Expansion.misses c x (128*D) → Small c n x D η → dist x y ≤ D → Small c n y D ε := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (256/ε) (by norm_num : (1:ℝ) < 2)
  let η := min (1/2) (ε/2/5^j)
  have b : 0 < η := by unfold η; positivity
  have u : 128/(2:ℝ)^j ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ e).mp hj]
  have v : η*5^j ≤ ε/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,b,?_⟩
  intro c x y n D p a h l z hz
  obtain ⟨K,_,k,g⟩ := CenterCount.propagation_cost x p (show D ≤ 8*D by linarith) j
  rw [show 1+8*D/(2*D)=5 by field_simp; ring] at k
  have outer := (h.mono p (min_le_left _ _)).outer p a
  have m : z ∈ ball x (8*D/4) :=
    ball_subset_ball' (by linarith only [dist_comm y x,l]) hz
  rw [dist_eq_norm]
  apply (g _ (128*D) (η*D) (by positivity) (by positivity) (displacement c n x (8*D))
    (fun z hz ↦ by rw [← dist_eq_norm]; exact outer z hz)
    (fun z hz ↦ by rw [← dist_eq_norm]; exact h z hz) z m).trans
  rw [mul_div_right_comm]
  linarith only [mul_le_mul_of_nonneg_right u p.le,mul_le_mul_of_nonneg_right v p.le,
    mul_le_mul_of_nonneg_right k (mul_pos b p).le]

/-- Iterating the tolerance choice handles every chain of bounded length. -/
public lemma chain (m : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ {c x z : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ}, 0 < D →
        (∀ y ∈ S, Expansion.misses c y (128*D)) →
        Small c n x D η → Circuit.linked S D x m z → Small c n z D ε := by
  induction m with
  | zero =>
    intro ε e
    refine ⟨ε,e,?_⟩
    intro c x z n D S _ _ h a
    rwa [show z = x from a]
  | succ m ih =>
    intro ε e
    obtain ⟨t,p,u⟩ := step e
    obtain ⟨η,b,w⟩ := ih (min ε t) (lt_min e p)
    refine ⟨η,b,?_⟩
    intro c x z n D S d a h s
    rcases s with v|⟨y,r,l,v⟩
    · exact (w d a h v).mono d (min_le_left _ _)
    exact u d (a y r) ((w d a h v).mono d (min_le_right _ _)) l

end Transport

/-- Small displacement on one disk propagates across any connected set
of bounded relative size with fixed relative clearance from the critical orbit. -/
public theorem transport (l : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c x : ℂ} {R : ℝ} {n : ℕ} {S : Set ℂ}, 0 < R →
      IsPreconnected S → x ∈ S → S ⊆ closedBall x (2*R) →
      (∀ z ∈ S, Expansion.misses c z (δ*R)) →
      (∀ z ∈ ball x (R/16), dist ((quad c)^[n] z) z ≤ ε*R) →
      ∀ z ∈ S, dist ((quad c)^[n] z) z ≤ R/32 := by
  let t := min (1/128) (δ/128)
  have p : 0 < t := by unfold t; positivity
  have a : t ≤ 1/128 := min_le_left _ _
  have b : t ≤ δ/128 := min_le_right _ _
  obtain ⟨m,r⟩ := Circuit.reach (2/t)
  obtain ⟨η,v,u⟩ := Transport.chain m 1 one_pos
  refine ⟨η*t,mul_pos v p,?_⟩
  intro c x R n S d k j h g f z w
  have q := mul_pos p d
  have e : t*R ≤ R/128 := by linarith only [mul_le_mul_of_nonneg_right a d.le]
  have s : S ⊆ closedBall x (2/t*(t*R)) := by
    rwa [← mul_assoc,div_mul_cancel₀ _ p.ne']
  have clear (y) (o : y ∈ S) : Expansion.misses c y (128*(t*R)) :=
    fun i m ↦ g y o i (ball_subset_ball (by
      linarith only [mul_le_mul_of_nonneg_right b d.le]) m)
  have start : Transport.Small c n x (t*R) η := by
    intro y o
    rw [← mul_assoc]
    exact f y (ball_subset_ball (by linarith only [e,d]) o)
  have finish := u q clear start (r k j w q s)
  exact (finish z (mem_ball_self q)).trans (by linarith only [e,d])

end
end MandelbrotArea.Periods.CenterGap
