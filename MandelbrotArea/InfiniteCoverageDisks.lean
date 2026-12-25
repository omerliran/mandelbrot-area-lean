module

public import MandelbrotArea.PeriodicRoots
public import MandelbrotArea.RadialSumBarrier
public import MandelbrotArea.AreaDisks
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-!
# From relative attracting disks to distinct witnesses of coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {c x y z a : ℂ} {D k R r : ℝ} {U : ↑components}

/-- Every individual attracting component stays some positive distance from
a parameter with arbitrarily large connected quadratic-like returns.
The limiting point of a cycle need not keep the same least period. -/
public theorem excludes (s : InfiniteReturns c) (H : ↑components) :
    c ∉ closure H.val := by
  intro e
  obtain ⟨z,_,f,d⟩ := RadialSum.near_layer (period_pos H)
    (closure_mono (period_spec H) e)
  exact d.not_gt (Susceptibility.repelling s _ (period_pos H) z f)

/-- No finite collection of attracting components can accumulate at this
parameter, even if the periods in the collection are unrelated. -/
public theorem distinct (s : InfiniteReturns c) (S : Set ↑components)
    (h : ∀ ε : ℝ, 0 < ε → ∃ U ∈ S, ∃ y ∈ U.val, dist c y < ε) :
    S.Infinite := by
  intro fin
  let T := ⋃ U ∈ S, closure U.val
  have closed : IsClosed T := fin.isClosed_biUnion (fun _ _ ↦ isClosed_closure)
  have v : c ∈ closure T := by
    refine Metric.mem_closure_iff.mpr fun ε p ↦ ?_
    obtain ⟨H,a,y,b,d⟩ := h ε p
    exact ⟨y,mem_iUnion₂.mpr ⟨H,a,subset_closure b⟩,d⟩
  rw [closed.closure_eq] at v
  obtain ⟨H,_,j⟩ := mem_iUnion₂.mp v
  exact excludes s H j

/-- Radius of a round disk of the same area as the component. -/
@[expose] public def areaRadius (H : ↑components) : ℝ :=
  √(volume.real H.val / π)

public lemma positive (H : ↑components) : 0 < areaRadius H :=
  Real.sqrt_pos.mpr (div_pos (component_area_pos H) Real.pi_pos)

public lemma radius_sq (H : ↑components) :
    areaRadius H ^ 2 * π = volume.real H.val := by
  rw [areaRadius,Real.sq_sqrt (div_nonneg (component_area_pos H).le Real.pi_pos.le),
    div_mul_cancel₀ _ Real.pi_pos.ne']

public lemma inscribed (p : 0 < r) (d : ball y r ⊆ U.val) :
    r ≤ areaRadius U := by
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ Real.pi_pos).mpr ?_)
  have v := measureReal_mono (μ := volume) d
    (measure_ne_top_of_subset (component_sub U) Interior.finite_M)
  rwa [measureReal_def (s := ball _ _),Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi] at v

/-- The first coefficient gives this comparison without the factor four
of an inscribed Koebe disk. -/
public lemma conformal (H : ↑components) : 1 / jac H ≤ areaRadius H := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (pow_pos (jac_pos H) 2) Real.pi_pos,one_mul,mul_comm]
  exact (center_estimate H).2

/-- A relative disk need not be centered at the superattracting parameter.
Only its own component needs the indicated radius estimate. -/
public theorem move_to_center (a : 0 < k) (p : 0 < R)
    (v : dist c y ≤ R) (d : ball y (k*R) ⊆ U.val)
    (w : dist y (central U).val ≤ D * areaRadius U) :
    dist c (central U).val ^ 2 * π ≤ (1/k + D)^2 * volume.real U.val := by
  have l : R ≤ 1/k * areaRadius U := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ a,mul_comm]
    exact inscribed (mul_pos a p) d
  have t : dist c (central U).val ≤ (1/k+D)*areaRadius U := by
    rw [add_mul]
    exact (dist_triangle c y _).trans (add_le_add (v.trans l) w)
  calc
    _ ≤ ((1/k+D)*areaRadius U)^2 * π :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg t _) Real.pi_pos.le
    _ = _ := by rw [mul_pow,mul_assoc,radius_sq]

/-- Infinitely many distinct witnesses imply the requested finite
collections, with the very same constant. -/
public theorem of_infinite (kp : 0 < k)
    (l : {U : ↑components | dist c (central U).val ^ 2 * π ≤ k * volume.real U.val}.Infinite) :
    Ample c := by
  refine ⟨k,kp,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨s,q,z⟩ := l.exists_subset_card_eq n
  refine ⟨s,z,fun H e ↦ ?_⟩
  have b : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (show dist c (central H).val ^ 2 * π ≤ k * volume.real H.val from q e).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right kp.le b) (component_area_pos H).le)

/-- The disk assertion at a sequence of scales and a shape bound imply
infinitely many components with a common bound on normalized distance. -/
public theorem uniform (s : InfiniteReturns c) (a : 0 < k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < ε ∧
      ∃ (U : ↑components) (y : ℂ), ball y (k*R) ⊆ U.val ∩ ball c R ∧
        dist y (central U).val ≤ D * areaRadius U) :
    {U : ↑components | dist c (central U).val ^ 2 * π ≤
      (1/k+D)^2 * volume.real U.val}.Infinite := by
  apply distinct s
  intro ε e
  obtain ⟨R,p,q,H,y,m,w⟩ := h ε e
  obtain ⟨v,u⟩ := m (mem_ball_self (mul_pos a p))
  have d := mem_ball.mp u
  rw [dist_comm] at d
  exact ⟨H,move_to_center a p d.le (fun _ x ↦ (m x).1) w,y,v,d.trans q⟩

/-- Applied to disks anywhere in the components, with size control
measured in units of the inverse multiplier derivative at zero. -/
public theorem disks (s : InfiniteReturns c) (a : 0 < k) (b : 0 ≤ D)
    (sh : ∀ (U : ↑components) (y : ℂ), y ∈ U.val →
      dist y (central U).val ≤ D * (1 / jac U))
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < ε ∧
      ∃ (U : ↑components) (y : ℂ), ball y (k*R) ⊆ U.val ∩ ball c R) :
    Ample c := by
  apply of_infinite (k := (1/k+D)^2) (by positivity)
  apply uniform s a
  intro ε e
  obtain ⟨R,p,q,H,y,m⟩ := h ε e
  exact ⟨R,p,q,H,y,m,(sh H y (m (mem_ball_self (mul_pos a p))).1).trans
    (mul_le_mul_of_nonneg_left (conformal H) b)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
