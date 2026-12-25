module

public import MandelbrotArea.TransverseSlice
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
# Local constancy of degree away from collisions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- A family with one fixed marked solution throughout the interpolation. -/
public structure Axis (F : ℂ → ℂ → ℂ) (U V E : Set ℂ) (x w : ℂ)
    : Prop extends Surface F U V E where
  point : x ∈ V
  value : w ∈ E
  mark : ∀ a ∈ U, F a x = w

public lemma near_rectangle {P : ℂ → ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 (a,x), P z.1 z.2) :
    ∃ δ > 0, ∀ b ∈ ball a δ, ∀ y ∈ ball x δ, P b y := by
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,p,fun b m y e ↦ u (show (b,y) ∈ ball (a,x) r from ?_)⟩
  rw [mem_ball,Prod.dist_eq]
  exact max_lt (mem_ball.mp m) (mem_ball.mp e)

public lemma Surface.stable_circle (l : Surface F U V E)
    (o : a ∈ U) (i : sphere x r ⊆ V) (p : 0 < r)
    (b : Power (fun y ↦ F a y - w) x n (sphere x r)) :
    ∀ᶠ z in 𝓝 (a,w), Power (fun y ↦ F z.1 y - z.2) x n (sphere x r) := by
  let G := fun z : ℂ × ℂ ↦ fun y ↦ F z.1 y - z.2
  refine Power.stable (F:=G) (s:=(a,w)) b p ?_ ?_
  · intro z m
    have c : ContinuousAt (fun v : (ℂ × ℂ) × ℂ ↦ (v.1.1,v.2)) ((a,w),z) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    exact ((l.at_pair o (i m)).comp (f:=fun v : (ℂ × ℂ) × ℂ ↦ (v.1.1,v.2))
      (x:=((a,w),z)) c).sub continuousAt_fst.snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (x:=(a,w)) (l.base.mem_nhds o)]
    with z u
  exact ((l.slice u).mono i).sub continuousOn_const

public lemma Axis.nonconstant (l : Axis F U V E x w) (o : a ∈ U)
    (v : OnlySheet (Fiber F w) a x) :
    ∃ y ∈ V, ∃ z ∈ V, F a y ≠ F a z := by
  obtain ⟨r,p,h⟩ := near_rectangle (P:=fun s t ↦ F s t = w → t = x) v
  have j := inter_mem (l.domain.mem_nhds l.point) (ball_mem_nhds x p)
  obtain ⟨z,⟨m,e⟩,i⟩ := (Eventually.and (mem_nhdsWithin_of_mem_nhds j)
    (eventually_mem_nhdsWithin (a:=x) (s:={x}ᶜ))).exists
  exact ⟨z,m,x,l.point,fun b ↦ i (h _ (mem_ball_self p) _ e (b.trans (l.mark _ o)))⟩

public lemma Axis.positive_at_mark (l : Axis F U V E x w) (o : a ∈ U)
    (v : OnlySheet (Fiber F w) a x) : Positive (fun y ↦ F a y - w) x := by
  rw [← l.mark _ o]
  exact l.positive o (l.nonconstant o v) l.point (by rw [l.mark _ o]; exact l.value)

/-- In the good region the local order of the marked solution is
constant on each sufficiently small parameter neighborhood. -/
public lemma Axis.local_order (l : Axis F U V E x w) (o : a ∈ U)
    (v : OnlySheet (Fiber F w) a x) (d : Order (fun y ↦ F a y - w) x n) :
    ∀ᶠ s in 𝓝 a, Order (fun y ↦ F s y - w) x n := by
  obtain ⟨δ,j,h⟩ := near_rectangle (P:=fun s t ↦ F s t = w → t = x) v
  obtain ⟨r,p,i,g⟩ := d.restrict (inter_mem (l.domain.mem_nhds l.point) (ball_mem_nhds x j))
  have b := l.stable_circle (w:=w) (x:=x) (r:=r) (n:=n) o
    (sphere_subset_closedBall.trans (i.trans inter_subset_left)) p
    (g.mono (fun _ m ↦ ⟨sphere_subset_closedBall m,sphere_ne p m⟩))
  filter_upwards [l.base.mem_nhds o,ball_mem_nhds a j,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually b] with s t e m
  refine ⟨sub_eq_zero.mpr (l.mark _ t),r,p,Power.inward m p ?_ ?_⟩
  · exact ((l.slice t).mono (sdiff_subset.trans (i.trans inter_subset_left))).sub
      continuousOn_const
  exact fun z u ↦ sub_ne_zero.mpr (fun k ↦ u.2 (h _ e _ (i u.1).2 k))

/-- Propagate the index along the connected region obtained by avoiding
parameters where other sheets collide with the mark. -/
public theorem Axis.transport_order (l : Axis F U V E x w) (d : IsPreconnected U)
    (o : a ∈ U) (v : OnlySheet (Fiber F w) a x)
    (m : b ∈ U) (u : OnlySheet (Fiber F w) b x)
    (t : Order (fun y ↦ F a y - w) x n) :
    Order (fun y ↦ F b y - w) x n := by
  have c (s) (p : s ∈ U) : CutAt (Fiber F w) s x := by
    rw [← l.mark _ p]
    exact l.cut _ p x l.point (by rw [l.mark _ p]; exact l.value)
  have k := (only_sheet_region l.base d c o v).2.1
  let J := fun s ↦ Order (fun y ↦ F s y - w) x n
  have e : J a ↔ J b := by
    refine k.induction₂ (fun s t ↦ J s ↔ J t) ?_
      (fun _ _ _ _ _ _ i j ↦ i.trans j) (fun _ _ _ _ i ↦ i.symm) ⟨o,v⟩ ⟨m,u⟩
    intro s h
    obtain ⟨j,_,i⟩ := l.positive_at_mark h.1 h.2
    filter_upwards [(l.local_order h.1 h.2 i).filter_mono nhdsWithin_le_nhds] with z r
    unfold J
    exact ⟨fun g ↦ (i.unique g) ▸ r,fun g ↦ (r.unique g) ▸ i⟩
  exact e.mp t

end
end MandelbrotArea.Periods.Parapuzzle
