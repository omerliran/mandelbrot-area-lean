module

public import MandelbrotArea.StationaryChart
public import MandelbrotArea.StationaryRatios
public import MandelbrotArea.StationaryBranch
import MandelbrotArea.AllSatellites
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The principal inverse over two periods

Compose the inverse fixing a cycle mark with itself on a smaller disk.
At each partial depth the derivative of the forward iterate times the
inverse slope is exactly the scale of the input chart.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {p m k j : ℕ} {r : ℕ → ℝ}
  {f g : ℂ → ℂ} {V : Set ℂ}

/-- The slope equation for any node, with an arbitrary input chart. -/
public lemma Inverse.mul_deriv (u : Inverse c m f g V) (hj : j ≤ m) (hw : w ∈ V) :
    mulAt c (node c m g j w) j * deriv (node c m g j) w = deriv f w := by
  have d : HasDerivAt f (mulAt c (node c m g j w) j * deriv (node c m g j) w) w := by
    apply ((state c (node c m g j w) j).2.comp w
      (u.analytic j w hw).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    filter_upwards [u.op.mem_nhds hw] with x hx using (u.iterate hj hx).symm
  exact d.deriv.symm

/-- No separate noncriticality assumption is needed along an inverse. -/
public lemma Inverse.node_deriv (u : Inverse c m f g V) (hj : j ≤ m) (hw : w ∈ V) :
    deriv (node c m g j) w = deriv f w / mulAt c (node c m g j w) j := by
  have d := u.mul_deriv hj hw
  have nz := left_ne_zero_of_mul (d.trans_ne (u.inj.deriv_ne_zero u.op hw (u.input w hw)))
  exact (eq_div_iff nz).mpr ((mul_comm _ _).trans d)

/-- The derivative at the full depth of the inverse fixing mark k. -/
public lemma principal_deriv (e : ExactMark c z p) (hk : k < p)
    (u : Inverse c (2*p) (chart (point c z k) (r k)) g V)
    (mem : 0 ∈ V) (base : g 0 = point c z k) :
    deriv g 0 = (r k : ℂ) / (mulAt c z p)^2 := by
  have per : point c (point c z k) p = point c z k :=
    (show IsPeriodicPt (quad c) p z from e.1).apply_iterate k
  have d := u.node_deriv (j := 2*p) le_rfl mem
  rwa [node_last,base,(chart_deriv _ _ _).deriv,Nat.mul_comm 2 p,
    NeutralCycle.weight_pow per,turn e (Nat.zero_lt_of_lt hk)] at d

/-- Uniform estimates on every partial node at the origin of the
input chart, valid on any domain of the principal inverse. -/
public lemma principal_bounds (e : ExactMark c z p) (h : 1 ≤ ‖mulAt c z p‖)
    (top : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hk : k < p)
    (u : Inverse c (2*p) (chart (point c z k) (r k)) g V)
    (mem : 0 ∈ V) (base : g 0 = point c z k) (j : ℕ) (hj : j ≤ 2*p) :
    node c (2*p) g j 0 = point c z (label p k j) ∧
      r (label p k j)/4 ≤ ‖deriv (node c (2*p) g j) 0‖ ∧
      ‖deriv (node c (2*p) g j) 0‖ ≤ r (label p k j) := by
  have mark : node c (2*p) g j 0 = point c z (label p k j) := by
    rw [node,base,label]
    unfold point
    rw [← iterate_add_apply,show 2*p-j+k = k+2*p-j by omega,
      (show IsPeriodicPt (quad c) p z from e.1).iterate_mod_apply]
  have rp := (fr k hk).1
  have d := congrArg norm (u.mul_deriv hj mem)
  rw [norm_mul,mark,(chart_deriv _ _ _).deriv,Complex.norm_real,Real.norm_of_nonneg rp.le] at d
  have pos := lt_of_le_of_ne (norm_nonneg _) (left_ne_zero_of_mul (d.trans_ne rp.ne')).symm
  obtain ⟨lo,hi⟩ := label_ratios e h s fr hk hj
  refine ⟨mark,(mul_le_mul_iff_right₀ pos).mp ?_,(mul_le_mul_iff_right₀ pos).mp ?_⟩
  · rw [← mul_div_assoc,d,div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm (r k)]
    exact hi.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) top 2).trans_eq (by norm_num)) rp.le)
  · rwa [d]

/-- A single inverse following the marked cycle for two periods, on
a disk independent of the period and the choice of starting mark. -/
public theorem principal (e : ExactMark c z p) (h : 1 ≤ ‖mulAt c z p‖)
    (top : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hk : k < p) :
    ∃ g : ℂ → ℂ, Inverse c (2*p) (chart (point c z k) (r k)) g (ball 0 (1/16)) ∧
      g 0 = point c z k ∧ ∀ j ≤ 2*p, node c (2*p) g j 0 = point c z (label p k j) ∧
        r (label p k j)/4 ≤ ‖deriv (node c (2*p) g j) 0‖ ∧
        ‖deriv (node c (2*p) g j) 0‖ ≤ r (label p k j) := by
  obtain ⟨rp,_,G,b⟩ := fr k hk
  have d : HasDerivAt ((quad c)^[p]) (mulAt c z p) (point c z k) := by
    rw [← turn e (Nat.zero_lt_of_lt hk) k]
    exact (state _ _ _).2
  have db : CenterGap.Back ((quad c)^[2*p]) (G ∘ G) (point c z k) (r k/8) := by
    rw [Nat.mul_comm 2 p,iterate_mul]
    exact b.step (m := 1) d h (by rwa [iterate_one])
  have maps : MapsTo (chart (point c z k) (r k)) (ball 0 (1/16))
      (ball (point c z k) (r k/8)) := by
    intro w hw
    rw [mem_ball,chart_center _ _ rp]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) rp).trans (by linarith)
  let g := (G ∘ G) ∘ chart (point c z k) (r k)
  have u : Inverse c (2*p) (chart (point c z k) (r k)) g (ball 0 (1/16)) :=
    ⟨isOpen_ball,(chart_injective _ rp).injOn,
      db.ana.comp (fun w _ ↦ chart_analytic _ _ w) maps,fun _ hw ↦ db.right _ (maps hw)⟩
  have base : g 0 = point c z k := by
    unfold g
    rw [comp_apply,chart_zero,db.fix]
  exact ⟨g,u,base,principal_bounds e h top s fr hk u (mem_ball_self (by norm_num)) base⟩

end
end MandelbrotArea.Periods.Stationary
