module

public import MandelbrotArea.SheetBasis
public import MandelbrotArea.SheetDomain
import MandelbrotArea.NeutralBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The competing multiplier gap on the inner half of a component

Continue a repelling marked cycle along the parameter chart of the
attracting component. The absence of neutral cycles keeps the motion
repelling, so Harnack's inequality transports the gap at the center.
-/

open Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle

variable {U : ↑components} {u z : ℂ} {n : ℕ}

private lemma mark_data {y : ℂ × ℂ} (hy : y ∈ markDomain n) (hu : u ∈ ball (0:ℂ) 1)
    (e : system (n+1) y = (0,Dirichlet.g U u)) :
    y.1 = Dirichlet.g U u ∧ ExactMark y.1 y.2 (n+1) ∧ ‖mulAt y.1 y.2 (n+1)‖ ≠ 1 := by
  have param : y.1 = Dirichlet.g U u := congrArg Prod.snd e
  have fix : point y.1 y.2 (n+1) = y.2 := sub_eq_zero.mp (congrArg Prod.fst e)
  have h : y.1 ∈ U.val := by
    rw [param,← Dirichlet.image]
    exact mem_image_of_mem _ hu
  have avoid : ‖mulAt y.1 y.2 (n+1)‖ ≠ 1 := by
    intro unit
    have b := NeutralCycle.boundary (c := y.1)
      (mem_iUnion.mpr ⟨n,y.2,(state _ _ _).1.trans fix,unit⟩)
    exact b.2 (interior_maximal (component_sub U) (component_open U.property) h)
  exact ⟨param,exact_of_mark fix (fun a ↦ avoid (by rw [a,norm_one])) hy,avoid⟩

private lemma motion (hu : u ∈ ball (0:ℂ) 1)
    (ex : ExactMark (Dirichlet.g U u) z (n+1))
    (rep : 1 < ‖mulAt (Dirichlet.g U u) z (n+1)‖) :
    ∃ m : ℂ → ℂ, AnalyticOnNhd ℂ m (ball 0 1) ∧
      m u = mulAt (Dirichlet.g U u) z (n+1) ∧ (∀ w ∈ ball (0:ℂ) 1, 1 < ‖m w‖) ∧
      ∃ a : ℂ, ExactMark (central U).val a (n+1) ∧ m 0 = mulAt (central U).val a (n+1) := by
  let P := fun w ↦ ((0:ℂ),Dirichlet.g U w)
  have an : AnalyticOnNhd ℂ P (ball 0 1) :=
    fun w hw ↦ analyticAt_const.prod ((inverseBranch (central U)).analytic w hw)
  have reg (y : ℂ × ℂ) (hy : y ∈ markDomain n) (w : ℂ) (hw : w ∈ ball (0:ℂ) 1)
      (e : system (n+1) y = P w) :
      y ∈ interior (markDomain n) ∧ Bijective (fderiv ℂ (system (n+1)) y) := by
    obtain ⟨param,mark,avoid⟩ := mark_data (U := U) hy hw e
    have ne : mulAt y.1 y.2 (n+1) ≠ 1 := fun a ↦ avoid (by rw [a,norm_one])
    have inside : y.1 ∈ M := param ▸ in_M (layer_graph (central U) hw)
    exact ⟨interior_mark mark ne (Or.inl inside),bijective_system ne⟩
  have ne : mulAt (Dirichlet.g U u) z (n+1) ≠ 1 := fun a ↦ rep.ne' (by rw [a,norm_one])
  have mem := interior_subset (interior_mark ex ne (Or.inl (in_M (layer_graph (central U) hu))))
  have start : system (n+1) (Dirichlet.g U u,z) = P u := Prod.ext (sub_eq_zero.mpr ex.1) rfl
  obtain ⟨Z,az,base,sol⟩ := lift_compact (domain_compact n) (an_system (n+1))
    isOpen_ball (convex_ball _ _) an reg hu mem start
  let m := NeutralCycle.weight (n+1) ∘ Z
  have am : AnalyticOnNhd ℂ m (ball 0 1) :=
    fun w hw ↦ (an_weight _ _).comp (az w hw)
  have init : m u = mulAt (Dirichlet.g U u) z (n+1) :=
    congrArg (NeutralCycle.weight (n+1)) base
  refine ⟨m,am,init,?_,(Z 0).2,?_⟩
  · intro w hw
    by_contra! h
    have t : 1 < ‖m u‖ := init.symm ▸ rep
    obtain ⟨v,hv,e⟩ := (convex_ball _ _).isPreconnected.intermediate_value hw hu
      am.continuousOn.norm (show 1 ∈ Icc ‖m w‖ ‖m u‖ from ⟨h,t.le⟩)
    exact (mark_data (U := U) (sol v hv).1 hv (sol v hv).2).2.2 e
  · have h : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
    obtain ⟨param,ex0,_⟩ := mark_data (U := U) (sol 0 h).1 h (sol 0 h).2
    have center : (Z 0).1 = (central U).val := param.trans (inverseBranch _).center
    rw [← center]
    exact ⟨ex0,rfl⟩

private lemma transport {m : ℂ → ℂ} {ε : ℝ} (ep : 0 < ε) (hu : ‖u‖ ≤ 1/2)
    (am : AnalyticOnNhd ℂ m (ball 0 1)) (rep : ∀ w ∈ ball (0:ℂ) 1, 1 < ‖m w‖)
    (gap : 1 + ε ≤ ‖m 0‖) : Real.exp (Real.log (1+ε)/3) ≤ ‖m u‖ := by
  have l : ‖u‖ < 1 := by linarith
  have a := (Perturbation.log_estimate am one_pos
    (fun w hw ↦ by rw [one_mul]; exact rep w hw) l).2
  simp only [one_mul] at a
  have b := rep _ (mem_ball_zero_iff.mpr l)
  rw [← Real.log_le_log_iff (Real.exp_pos _) (one_pos.trans b),Real.log_exp]
  linarith only [a,Real.log_le_log (by positivity) gap,
    mul_le_mul_of_nonneg_right hu (Real.log_pos (rep _ (mem_ball_self one_pos))).le,
    mul_le_mul_of_nonneg_right hu (Real.log_pos b).le]

/-- On the inner half of every multiplier chart the other repelling cycles
of the same exact period are uniformly separated from the unit circle. -/
public theorem core :
    ∃ L : ℝ, 1 < L ∧ ∀ {U : ↑components} {u z : ℂ}, ‖u‖ ≤ 1/2 →
      ExactMark (Dirichlet.g U u) z (period U) →
      1 < ‖mulAt (Dirichlet.g U u) z (period U)‖ →
      L ≤ ‖mulAt (Dirichlet.g U u) z (period U)‖ := by
  obtain ⟨ε,ep,gap⟩ := CenterGap.uniform
  have pos := Real.log_pos (show 1 < 1+ε by linarith)
  refine ⟨Real.exp (Real.log (1+ε)/3),Real.one_lt_exp_iff.mpr (by positivity),?_⟩
  intro U u z hu ex rep
  have p : period U = index (central U)+1 := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos U)]
  rw [p] at ex rep ⊢
  obtain ⟨m,am,init,r,a,e,v⟩ := motion (mem_ball_zero_iff.mpr (by linarith : ‖u‖ < 1)) ex rep
  have fix := (zero_start _ _).trans (index_spec (central U)).1
  have ne := norm_pos_iff.mp (one_pos.trans (r _ (mem_ball_self one_pos)))
  rw [← init]
  apply transport ep hu am r
  rw [v] at ne ⊢
  exact gap (Nat.succ_pos _) le_rfl fix e ne

end
end MandelbrotArea.Periods.Sheets
