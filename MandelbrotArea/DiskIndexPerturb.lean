module

public import MandelbrotArea.DiskIndexPower
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Index under perturbations and the order of an analytic zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

public lemma Logged.comp (d : Logged f S) (c : ContinuousOn g T) (m : MapsTo g T S) :
    Logged (f ∘ g) T := by
  obtain ⟨h,b,e⟩ := d
  exact ⟨h ∘ g,b.comp c m,fun z hz ↦ e _ (m hz)⟩

public lemma small_log (d : ContinuousOn f S) (m : ∀ z ∈ S, ‖f z - 1‖ < 1) :
    Logged f S := by
  have j : Logged id (ball (1:ℂ) 1) := by
    refine convex_log (convex_ball _ _) (mem_ball_self one_pos) continuousOn_id ?_
    intro z hz h
    change z = 0 at h
    subst z
    simp at hz
  exact j.comp d (fun z hz ↦ mem_ball.mpr (by rw [dist_eq_norm]; exact m _ hz))

/-- A strict Rouché inequality preserves a disk factorization. -/
public lemma Power.perturb (d : Power f x n S) (c : ContinuousOn g S)
    (m : ∀ z ∈ S, ‖g z - f z‖ < ‖f z‖) : Power g x n S := by
  have e (z) (h : z ∈ S) : f z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (m z h))
  have l : Logged (fun z ↦ g z / f z) S := by
    refine small_log (c.div d.continuous e) (fun z h ↦ ?_)
    rw [div_sub_one (e z h),norm_div,div_lt_one (norm_pos_iff.mpr (e z h))]
    exact m z h
  exact (d.mul_logged l).congr (fun z h ↦ mul_div_cancel₀ (g z) (e z h))

public lemma power_linear (x : ℂ) (S : Set ℂ) :
    Power (fun z ↦ z-x) x 1 S :=
  ⟨fun _ ↦ 0,continuousOn_const,by simp⟩

public lemma power_shift (m : y ∈ ball x r) :
    Power (fun z ↦ z-y) x 1 (sphere x r) := by
  refine (power_linear x _).perturb (continuousOn_id.sub continuousOn_const) ?_
  intro z h
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,← dist_eq_norm,mem_sphere.mp h,dist_comm]
  exact mem_ball.mp m

public lemma Order.isolate (d : Order f x n) : ∀ᶠ z in 𝓝 x, f z = 0 → z = x := by
  obtain ⟨_,r,p,v⟩ := d
  filter_upwards [closedBall_mem_nhds x p] with z h e
  exact by_contradiction (fun b ↦ v.nonzero ⟨h,b⟩ b e)

/-- Multiplication by a nonvanishing continuous germ preserves the index. -/
public lemma Order.mul_unit (d : Order f x n) (e : g =ᶠ[𝓝 x] (fun z ↦ f z * h z))
    (c : ∀ᶠ z in 𝓝 x, ContinuousAt h z) (u : h x ≠ 0) : Order g x n := by
  refine ⟨by rw [e.eq_of_nhds,d.1,zero_mul],?_⟩
  obtain ⟨_,r,p,v⟩ := d
  obtain ⟨R,q,w⟩ := nhds_basis_closedBall.mem_iff.mp
    (Eventually.and (show ∀ᶠ z in 𝓝 x, z ∈ closedBall x r from closedBall_mem_nhds x p)
      ((show ∀ᶠ z in 𝓝 x, f z * h z = g z from e.symm).and (c.and (c.self_of_nhds.eventually_ne u))))
  have b (z) (k : z ∈ closedBall x R) := w k
  have l : Logged h (closedBall x R) := convex_log (convex_closedBall _ _)
    (mem_closedBall_self q.le) (continuousOn_of_forall_continuousAt fun z k ↦ (b z k).2.2.1)
    (fun z k ↦ (b z k).2.2.2)
  refine ⟨R,q,?_⟩
  exact ((v.mono (sdiff_subset_sdiff_left (fun z k ↦ (b z k).1))).mul_logged
    (l.mono sdiff_subset)).congr (fun z k ↦ (b z k.1).2.1)

/-- The ordinary holomorphic vanishing order gives a strictly positive index. -/
public theorem analytic_order (d : AnalyticAt ℂ f x) (e : f x = 0)
    (t : ¬∀ᶠ z in 𝓝 x, f z = 0) : ∃ n > 0, Order f x n := by
  obtain ⟨g,c,b,v⟩ := d.analyticOrderAt_ne_top.mp (mt analyticOrderAt_eq_top.mp t)
  let n := analyticOrderNatAt f x
  have l : f =ᶠ[𝓝 x] (fun z ↦ (z-x)^n * g z) := by simpa only [smul_eq_mul] using v
  have p : 0 < n := by
    by_contra! h
    apply b
    simpa [Nat.eq_zero_of_le_zero h,e] using l.eq_of_nhds.symm
  refine ⟨n,p,Order.mul_unit (f := fun z ↦ (z-x)^n) ?_ l
    (c.eventually_analyticAt.mono (fun z h ↦ h.continuousAt)) b⟩
  refine ⟨by simp [p.ne'],1,one_pos,?_⟩
  simpa only [one_mul] using (power_linear x (closedBall x 1 \ {x})).pow n

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
