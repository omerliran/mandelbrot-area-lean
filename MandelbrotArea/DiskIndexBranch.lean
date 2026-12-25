module

public import MandelbrotArea.DiskIndexRoot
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
# Simple branching relative to an arbitrary selected set of values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

public lemma Order.restrict (l : Order f x n) (u : U ∈ 𝓝 x) :
    ∃ r > 0, closedBall x r ⊆ U ∧ Power f x n (closedBall x r \ {x}) := by
  obtain ⟨_,R,p,h⟩ := l
  obtain ⟨r,q,j⟩ := nhds_basis_closedBall.mem_iff.mp u
  exact ⟨min r R,lt_min q p,(closedBall_subset_closedBall (min_le_left _ _)).trans j,
    h.mono (sdiff_subset_sdiff_left (closedBall_subset_closedBall (min_le_right _ _)))⟩

public lemma Power.lower_bound_at (l : Power (fun z ↦ f z - w) x n (closedBall x r \ {x}))
    (e : f x = w) (p : 0 < r) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∀ᶠ v in 𝓝 w, v ≠ w → ∀ s : Finset ℂ,
      (∀ z ∈ ball x r, f z = v → z ∈ s) → n ≤ s.card := by
  have b : Tendsto (fun v : ℂ ↦ v - w) (𝓝 w) (𝓝 0) := by
    have t : ContinuousAt (fun v : ℂ ↦ v - w) w := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using t.tendsto
  filter_upwards [b.eventually (l.lower_bound (sub_eq_zero.mpr e) p q
    (c.sub continuousOn_const))] with v h i s a
  exact h (sub_ne_zero.mpr i) s (fun z m g ↦ a z m (sub_left_inj.mp g))

/-- Every sufficiently close distinct value with positive local indices
has exactly n solutions in the disk, and every solution is simple. -/
public theorem Power.split (l : Power (fun z ↦ f z - w) x n (closedBall x r \ {x}))
    (e : f x = w) (p : 0 < r) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∀ᶠ v in 𝓝 w, v ≠ w →
      (∀ z ∈ closedBall x r, f z = v → Positive (fun y ↦ f y - v) z) →
      ∃ s : Finset ℂ, s.card = n ∧ (∀ z, z ∈ s ↔ z ∈ closedBall x r ∧ f z = v) ∧
        ∀ z ∈ s, Order (fun y ↦ f y - v) z 1 := by
  have b : Power (fun z ↦ f z - w) x n (sphere x r) :=
    l.mono (fun _ m ↦ ⟨sphere_subset_closedBall m,sphere_ne p m⟩)
  filter_upwards [b.nearby p (c.mono sphere_subset_closedBall),l.lower_bound_at e p q c]
    with v u a i j
  obtain ⟨m,s,t,g,k,y⟩ := count p (c.sub (continuousOn_const (c:=v)))
    (fun _ o ↦ u.nonzero o (sphere_ne p o)) (fun z o h ↦ j _ o (sub_eq_zero.mp h))
  have h (z) : z ∈ s ↔ z ∈ closedBall x r ∧ f z = v := by
    simpa only [Pi.sub_apply,sub_eq_zero] using g z
  have o := a i s (fun z w d ↦ (h z).mpr ⟨ball_subset_closedBall w,d⟩)
  have j := t.unique u p
  exact ⟨s,le_antisymm (k.trans_eq j) o,h,y (j.trans_le o)⟩

/-- Injectivity on a selected locus suffices to force degree one,
even without any information on local indices above its complement. -/
public theorem Positive.simple_of_inj (l : Positive (fun y ↦ f y - f x) x)
    (u : U ∈ 𝓝 x) (c : ContinuousOn f U)
    (h : InjOn f (U ∩ f ⁻¹' E)) (m : ∃ᶠ y in 𝓝 (f x), y ∈ E ∧ y ≠ f x) :
    Order (fun y ↦ f y - f x) x 1 := by
  obtain ⟨n,q,d⟩ := l
  obtain ⟨r,p,b,v⟩ := d.restrict u
  have t : Power (fun z ↦ f z - f x) x n (sphere x r) :=
    v.mono (fun _ w ↦ ⟨sphere_subset_closedBall w,sphere_ne p w⟩)
  have a := c.mono b
  obtain ⟨y,⟨i,k⟩,g,z,w,e⟩ := (m.and_eventually
    ((v.lower_bound_at rfl p q a).and (t.covers p q a))).exists
  have j : n ≤ ({z} : Finset ℂ).card := by
    refine g k _ (fun a o d ↦ Finset.mem_singleton.mpr ?_)
    exact h ⟨b (ball_subset_closedBall o),show f a ∈ E from d.symm ▸ i⟩
      ⟨b (ball_subset_closedBall w),show f z ∈ E from e.symm ▸ i⟩ (d.trans e.symm)
  rw [Finset.card_singleton] at j
  exact (le_antisymm j q) ▸ d

/-- Degree exceeding one occurs only at isolated points, relative to
the selected locus. No degree hypothesis outside it is needed. -/
public theorem punctured_simple (u : U ∈ 𝓝 x) (c : ContinuousOn f U) (b : f x ∈ E)
    (h : ∀ y ∈ U, f y ∈ E → Positive (fun z ↦ f z - f y) y) :
    ∀ᶠ y in 𝓝[≠] x, f y ∈ E → Order (fun z ↦ f z - f y) y 1 := by
  obtain ⟨n,q,d⟩ := h _ (mem_of_mem_nhds u) b
  obtain ⟨r,p,m,l⟩ := d.restrict u
  have t := (c.continuousAt u).eventually (l.split rfl p q (c.mono m))
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds x p),t.filter_mono nhdsWithin_le_nhds] with y i j k e
  have a : f y ≠ f x := sub_ne_zero.mp (l.nonzero ⟨j,i⟩ i)
  have v (z) (w : z ∈ closedBall x r) (g : f z = f y) :
      Positive (fun t ↦ f t - f y) z := by
    rw [← g]
    exact h _ (m w) (g.symm ▸ e)
  obtain ⟨s,_,o,g⟩ := k a v
  exact g y ((o y).mpr ⟨j,rfl⟩)

/-- Only countably many selected points can fail the degree-one test. -/
public theorem countable_exceptions (o : IsOpen U) (c : ContinuousOn f U)
    (h : ∀ y ∈ U, f y ∈ E → Positive (fun z ↦ f z - f y) y) :
    {y ∈ U | f y ∈ E ∧ ¬ Order (fun z ↦ f z - f y) y 1}.Countable := by
  refine IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_iff_nhdsNE.mpr ?_)
  intro x v
  rw [inf_principal_eq_bot]
  filter_upwards [punctured_simple (o.mem_nhds v.1) c v.2.1 h] with y m
  exact fun a ↦ a.2.2 (m a.2.1)

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
