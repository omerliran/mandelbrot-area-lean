module

public import MandelbrotArea.CenterGapBranch
public import MandelbrotArea.MarkedZero
import MandelbrotArea.AllSatellites
import MandelbrotArea.LittleFilled
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Inverse disks on a common derivative scale

Starting with small disks around the marks, double the common scale
until separation or the existence of an inverse branch first fails.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a : ℂ} {p : ℕ}

/-- The disk at each mark excludes the other marks and carries the
inverse of one return fixing that mark. -/
@[expose] public def Frame (c z : ℂ) (p : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ i < p, 0 < r i ∧
    (∀ j < p, i ≠ j → r i ≤ dist (point c z i) (point c z j)) ∧
    ∃ g, CenterGap.Back ((quad c)^[p]) g (point c z i) (r i)

private lemma inverse_disk (fix : (quad c)^[p] a = a) (ne : mulAt c a p ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ g, CenterGap.Back ((quad c)^[p]) g a r := by
  have an := Renorm.iterate_entire c p a (mem_univ _)
  have d : deriv ((quad c)^[p]) a ≠ 0 := by rw [(state c a p).2.deriv]; exact ne
  have h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = a ∧
      ∀ᶠ w in 𝓝 a, (quad c)^[p] (g w) = w := by
    have j := an.analyticAt_localInverse d
    have l := (an.hasStrictDerivAt.eventually_left_inverse d).self_of_nhds
    have u := an.hasStrictDerivAt.eventually_right_inverse d
    rw [fix] at j l u
    exact ⟨_,j,l,u⟩
  obtain ⟨g,b,v,u⟩ := h
  obtain ⟨R,rp,m⟩ := Metric.mem_nhds_iff.mp (b.eventually_analyticAt.and u)
  refine ⟨R,rp,fun r pos le ↦ ⟨g,pos,?_,v,?_⟩⟩
  · exact fun _ l ↦ (m (ball_subset_ball le l)).1
  · exact fun _ l ↦ (m (ball_subset_ball le l)).2

private lemma small (e : ExactMark c z p) (hp : 0 < p) (ne : mulAt c z p ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Frame c z p (fun i ↦ t * ‖mulAt c z i‖) := by
  refine (eventually_all_finite (finite_Iio p)).mpr ?_
  intro i hi
  have pos := norm_pos_iff.mpr (earlier_nonzero ne i (show i < p from hi).le)
  have fix := (show IsPeriodicPt (quad c) p z from e.1).apply_iterate i
  have nz : mulAt c (point c z i) p ≠ 0 := (NeutralCycle.weight_turn hp e.1 i).trans_ne ne
  obtain ⟨R,rp,h⟩ := inverse_disk fix nz
  have shrinks (b : ℝ) (bp : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖mulAt c z i‖ < b :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (show (0:ℝ) * ‖mulAt c z i‖ < b by rwa [zero_mul])))
  have sep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ Iio p, i ≠ j →
      t * ‖mulAt c z i‖ ≤ dist (point c z i) (point c z j) := by
    refine (eventually_all_finite (finite_Iio p)).mpr ?_
    intro j hj
    by_cases k : i = j
    · exact Eventually.of_forall fun _ l ↦ (l k).elim
    have apart : point c z i ≠ point c z j := by
      rcases lt_or_gt_of_ne k with l|l
      · exact e.distinct l hj
      · exact (e.distinct l hi).symm
    exact (shrinks _ (dist_pos.mpr apart)).mono fun _ v _ ↦ v.le
  have above : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [above,sep,shrinks R rp] with t tp s b
  exact ⟨mul_pos tp pos,s,h _ (mul_pos tp pos) b.le⟩

/-- Choose a common multiplier for the derivative scales so that every
disk works, but doubling all the radii would fail at some mark. -/
public theorem frame (e : ExactMark c z p) (hp : 2 ≤ p) (ne : mulAt c z p ≠ 0) :
    ∃ r : ℕ → ℝ, (∀ i < p, r i = r 0 * ‖mulAt c z i‖) ∧
      Frame c z p r ∧ ¬ Frame c z p (fun i ↦ 2 * r i) := by
  have h : 0 < p := by omega
  obtain ⟨t,start⟩ := (small e h ne).exists
  let r := fun (n i : ℕ) ↦ 2^n * t * ‖mulAt c z i‖
  have center (n : ℕ) : r n 0 = 2^n * t := by
    simp only [r,show mulAt c z 0 = 1 from rfl,norm_one,mul_one]
  have tp : 0 < t := by
    simpa only [show mulAt c z 0 = 1 from rfl,norm_one,mul_one] using (start 0 h).1
  have stop : ∃ n : ℕ, ¬ Frame c z p (r n) := by
    obtain ⟨n,l⟩ := pow_unbounded_of_one_lt
      (dist (point c z 0) (point c z 1) / t) (by norm_num : (1:ℝ) < 2)
    refine ⟨n,fun f ↦ ?_⟩
    have bound := (f 0 h).2.1 1 hp Nat.zero_ne_one
    rw [center] at bound
    exact ((div_lt_iff₀ tp).mp l).not_ge bound
  have fails := Nat.find_spec stop
  have nz : Nat.find stop ≠ 0 := by
    intro eq
    rw [eq] at fails
    exact fails (by simpa only [r,pow_zero,one_mul] using start)
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  refine ⟨r k,fun i _ ↦ by rw [center],
    not_not.mp (Nat.find_min stop (show k < Nat.find stop by rw [eq]; omega)),?_⟩
  have next : r (k+1) = fun i ↦ 2 * r k i := by
    funext i
    simp only [r,pow_succ',mul_assoc]
  rwa [eq,next] at fails

end
end MandelbrotArea.Periods.Stationary
