module

public import MandelbrotArea.TransverseTube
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
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-!
# Selection on a common disk and transfer of a null set of labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Compactness and uniqueness keep all solutions in a prescribed open
neighborhood under simultaneous variation of parameter and target. -/
public lemma Surface.confine (l : Surface F U V E) (o : a ∈ U)
    (k : IsCompact S) (i : S ⊆ V) (d : IsOpen T)
    (h : ∀ z ∈ S, F a z = w → z ∈ T) :
    ∀ᶠ p in 𝓝 (a,w), ∀ y ∈ S, F p.1 y = p.2 → y ∈ T := by
  have v : ∀ᶠ p in 𝓝 (a,w), ∀ z ∈ S \ T, F p.1 z ≠ p.2 := by
    refine tube (k.diff d) (fun y m ↦ ?_)
    have b : ContinuousAt (fun z : (ℂ × ℂ) × ℂ ↦ (z.1.1,z.2)) ((a,w),y) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    have e : ContinuousAt (fun z : (ℂ × ℂ) × ℂ ↦ F z.1.1 z.2) ((a,w),y) :=
      (l.at_pair o (i m.1)).comp (f:=fun z : (ℂ × ℂ) × ℂ ↦ (z.1.1,z.2))
        (x:=((a,w),y)) b
    exact (e.sub continuousAt_fst.snd).eventually_ne
      (sub_ne_zero.mpr (fun r ↦ m.2 (h _ m.1 r))) |>.mono
        (fun _ r ↦ sub_ne_zero.mp r)
  exact v.mono (fun _ g y m e ↦ by_contradiction (fun u ↦ g y ⟨m,u⟩ e))

public lemma Surface.continuous_choice (l : Surface F U V E) (o : a ∈ U)
    (k : IsCompact S) (i : S ⊆ V)
    (h : ∀ᶠ t in 𝓝 a, f t ∈ S ∧ F t (f t) = w)
    (e : ∀ z ∈ S, F a z = w → z = f a) : ContinuousAt f a := by
  refine Metric.continuousAt_iff'.mpr (fun ε p ↦ ?_)
  have g := l.confine (w:=w) o k i (isOpen_ball (x:=f a) (ε:=ε))
    (fun z m q ↦ (e z m q).symm ▸ mem_ball_self p)
  filter_upwards [h,(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually g] with y m j
  exact mem_ball.mp (j _ m.1 m.2)

/-- Transfer planar nullity directly between two fibers of inverse images.
The selected values T need not form an open or a measurable set. -/
public theorem Surface.inverse_slices (l : Surface F U V E)
    (u : IsOpen S) (b₀ : IsPreconnected S) (i : S ⊆ U)
    (d : closedBall x r ⊆ V) (p : 0 < r) (j : T ⊆ E)
    (h : ∀ s ∈ S, ∀ v ∈ T, ∃! z, z ∈ closedBall x r ∧ F s z = v)
    (α : a ∈ S) (β : b ∈ S) :
    volume (closedBall x r ∩ F a ⁻¹' T) = 0 ↔
      volume (closedBall x r ∩ F b ⁻¹' T) = 0 := by
  have q (s) (k : s ∈ S) (v) (e : v ∈ T) :
      ∃ z, z ∈ closedBall x r ∧ F s z = v := (h _ k _ e).exists
  choose! A m g using q
  have z (s) (k : s ∈ S) : A s '' T = closedBall x r ∩ F s ⁻¹' T := by
    ext y
    constructor
    · rintro ⟨v,n,rfl⟩
      exact ⟨m _ k _ n,show F s (A s v) ∈ T from (g _ k _ n).symm ▸ n⟩
    intro n
    exact ⟨F s y,n.2,(h _ k _ n.2).unique ⟨m _ k _ n.2,g _ k _ n.2⟩ ⟨n.1,rfl⟩⟩
  rw [← z _ α,← z _ β]
  apply analytic_fiber_transfer (W:=Fiber F) u b₀ _ _ _ _ _ α β
  · intro v n s k
    apply ContinuousAt.continuousWithinAt
    refine l.continuous_choice (w:=v) (i k) (isCompact_closedBall _ _) d ?_ ?_
    · filter_upwards [u.mem_nhds k] with t a
      exact ⟨m _ a _ n,g _ a _ n⟩
    exact fun y b e ↦ (h _ k _ n).unique ⟨b,e⟩ ⟨m _ k _ n,g _ k _ n⟩
  · intro s k v n w e a
    exact (g _ k _ n).symm.trans ((congrArg (F s) a).trans (g _ k _ e))
  · intro v n s k
    have t := l.cut _ (i k) _ (d (m _ k _ n)) (by rw [g _ k _ n]; exact j n)
    rwa [g _ k _ n] at t
  · exact fun v n s k ↦ g _ k _ n
  intro v n s k
  have t : ∃ y ∈ V, F s y ≠ v := by
    obtain ⟨y,e⟩ := (NormedSpace.sphere_nonempty (x:=x)).mpr p.le
    by_contra! u
    have a := mem_closedBall_self (x:=x) p.le
    have b := sphere_subset_closedBall e
    exact sphere_ne p e ((h _ k _ n).unique ⟨b,u _ (d b)⟩ ⟨a,u _ (d a)⟩)
  have w (y) (f : y ∈ V) (e : F s y = v) : CutAt (Fiber F v) s y := by
    rw [← e]
    exact l.cut _ (i k) _ f (e.symm ▸ j n)
  have y := isolated_vertical l.domain l.connected (l.slice (i k)) w t (d (m _ k _ n))
  filter_upwards [eventually_mem_nhdsWithin,y.filter_mono nhdsWithin_le_nhds] with a c e
  exact fun r ↦ c (e r)

end
end MandelbrotArea.Periods.Parapuzzle
