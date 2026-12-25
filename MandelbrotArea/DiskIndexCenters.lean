module

public import MandelbrotArea.DiskIndexStability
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Choose

/-!
# Positivity on a closed locus by accumulation of special fibers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Weighted degree is positive at an isolated point whenever parameters
with an entirely positive fiber accumulate there. Only continuity is
required at the given point. -/
public theorem positive_of_frequent (d : U ∈ 𝓝 x) (c : ContinuousOn f U)
    (q : ∀ᶠ z in 𝓝 x, f z = f x → z = x)
    (t : ∃ᶠ y in 𝓝 x, ∀ z ∈ U, f z = f y → Positive (fun v ↦ f v - f y) z) :
    Positive (fun v ↦ f v - f x) x := by
  obtain ⟨r,p,v⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem d (show {z | f z = f x → z = x} ∈ 𝓝 x from q))
  have m : closedBall x r ⊆ U := v.trans inter_subset_left
  have b (z) (h : z ∈ sphere x r) : f z ≠ f x :=
    fun e ↦ sphere_ne p h ((v (sphere_subset_closedBall h)).2 e)
  have h := nearby_inequality (isCompact_sphere _ _)
    ((c.mono m).mono sphere_subset_closedBall) b
  have a := Power.of_nearby p ((c.mono m).mono sphere_subset_closedBall) b
  obtain ⟨y,o,l,j,i⟩ := (t.and_eventually (Eventually.and
    (show ∀ᶠ y in 𝓝 x, y ∈ ball x r from ball_mem_nhds x p)
    ((c.continuousAt d).eventually (h.and a)))).exists
  have e (z) (w : z ∈ sphere x r) : f z - f y ≠ 0 := by
    intro n
    have s := j z w
    rw [n,zero_sub,norm_neg] at s
    exact lt_irrefl _ s
  obtain ⟨n,s,g,u,r₀,_⟩ := count p ((c.mono m).sub continuousOn_const) e
    (fun z w eq ↦ o z (m w) (sub_eq_zero.mp eq))
  have l₀ := (u y).mpr ⟨ball_subset_closedBall l,sub_self _⟩
  refine ⟨n,(Finset.card_pos.mpr ⟨y,l₀⟩).trans_le r₀,sub_self _,r,p,?_⟩
  exact (i n g).inward p (((c.mono m).sub continuousOn_const).mono sdiff_subset)
    (fun z w ↦ sub_ne_zero.mpr (fun E ↦ w.2 ((v w.1).2 E)))

public theorem positive_of_analytic (d : AnalyticAt ℂ f x)
    (q : ∀ᶠ z in 𝓝 x, f z = f x → z = x) :
    Positive (fun v ↦ f v - f x) x := by
  refine analytic_order (d.sub analyticAt_const) (sub_self _) ?_
  intro a
  have k : ∀ᶠ z in 𝓝 x, z = x := (q.and a).mono (fun _ v ↦ v.1 (sub_eq_zero.mp v.2))
  obtain ⟨z,r,w⟩ := ((k.filter_mono (nhdsWithin_le_nhds (s:={x}ᶜ))).and
    eventually_mem_nhdsWithin).exists
  exact w r

/-- Abstract center-density criterion. The special values can be any
subset of the selected target. Holomorphy is required over those values
and at the points where the density alternative is not used. -/
public theorem positive_of_centers (d : U ∈ 𝓝 x) (c : ContinuousOn f U)
    (m : f x ∈ E) (b : S ⊆ E)
    (q : ∀ z ∈ U, f z ∈ E → ∀ᶠ y in 𝓝 z, f y = f z → y = z)
    (a : ∀ z ∈ U, f z ∈ S → AnalyticAt ℂ f z)
    (v : AnalyticAt ℂ f x ∨ x ∈ closure (f ⁻¹' S)) :
    Positive (fun y ↦ f y - f x) x := by
  have u := q _ (mem_of_mem_nhds d) m
  rcases v with h|h
  · exact positive_of_analytic h u
  apply positive_of_frequent d c u
  refine (mem_closure_iff_frequently.mp h).mono (fun y hy z hz e ↦ ?_)
  have l : f z ∈ S := e.symm ▸ (show f y ∈ S from hy)
  rw [← e]
  exact positive_of_analytic (a _ hz l) (q _ hz (b l))

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
