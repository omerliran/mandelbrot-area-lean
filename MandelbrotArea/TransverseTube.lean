module

public import MandelbrotArea.TransverseAxis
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
# A common disk of unique solutions around any simple solution
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

public lemma Surface.one_solution (l : Surface F U V E) (o : a ∈ U)
    (m : w ∈ E) (i : closedBall x r ⊆ V) (p : 0 < r)
    (h : Power (fun y ↦ F a y - w) x 1 (sphere x r)) :
    ∃! z, z ∈ closedBall x r ∧ F a z = w := by
  have c := ((l.slice o).mono i).sub (continuousOn_const (c:=w))
  obtain ⟨y,b,e⟩ := h.exists_root p one_pos c
  obtain ⟨z,u⟩ := (NormedSpace.sphere_nonempty (x:=x)).mpr p.le
  have q : F a z ≠ w := sub_ne_zero.mp (h.nonzero u (sphere_ne p u))
  have s : F a y = w := sub_eq_zero.mp e
  have t := h.single p c (fun v₀ j g ↦ by
    have d : F a v₀ = w := sub_eq_zero.mp g
    rw [← d]
    exact l.positive o ⟨z,i (sphere_subset_closedBall u),y,i (ball_subset_closedBall b),
      fun v ↦ q (v.trans s)⟩ (i j) (d.symm ▸ m))
  simpa only [sub_eq_zero] using t

/-- A simple solution yields a common closed disk with a unique solution
for every nearby parameter and every nearby selected target. -/
public theorem Surface.tube_at (l : Surface F U V E) (o : a ∈ U) (b : x ∈ V)
    (h : Order (fun z ↦ F a z - w) x 1) :
    ∃ r > 0, closedBall x r ⊆ V ∧ ∃ δ > 0, ball a δ ⊆ U ∧
      ∀ s ∈ ball a δ, ∀ v ∈ ball w δ ∩ E,
        ∃! z, z ∈ closedBall x r ∧ F s z = v := by
  obtain ⟨r,p,i,g⟩ := h.restrict (l.domain.mem_nhds b)
  have q : Power (fun z ↦ F a z - w) x 1 (sphere x r) :=
    g.mono (fun _ e ↦ ⟨sphere_subset_closedBall e,sphere_ne p e⟩)
  have j := l.stable_circle o (sphere_subset_closedBall.trans i) p q
  obtain ⟨δ,d,u⟩ := near_rectangle (P:=fun s v ↦ s ∈ U ∧
    Power (fun z ↦ F s z - v) x 1 (sphere x r)) ((continuousAt_fst.eventually
      (show ∀ᶠ s in 𝓝 a, s ∈ U from l.base.mem_nhds o)).and j)
  exact ⟨r,p,i,δ,d,fun s k ↦ (u _ k _ (mem_ball_self d)).1,
    fun s k v e ↦ l.one_solution (u _ k _ e.1).1 e.2 i p (u _ k _ e.1).2⟩

public theorem Axis.only_of_simple (l : Axis F U V E x w) (o : a ∈ U)
    (h : Order (fun z ↦ F a z - w) x 1) : OnlySheet (Fiber F w) a x := by
  obtain ⟨r,p,_,δ,d,i,j⟩ := l.tube_at o l.point h
  have b : ball a δ ×ˢ ball x r ∈ 𝓝 (a,x) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self d,mem_ball_self p⟩
  filter_upwards [b] with v m e
  exact (j _ m.1 _ ⟨mem_ball_self d,l.value⟩).unique
    ⟨ball_subset_closedBall m.2,e⟩ ⟨mem_closedBall_self p.le,l.mark _ (i m.1)⟩

/-- The mark has degree one wherever it can be isolated uniformly, once
it has degree one at a single parameter. -/
public theorem Axis.simple_region (l : Axis F U V E x w) (k : IsPreconnected U)
    (o : a ∈ U) (h : Order (fun z ↦ F a z - w) x 1) :
    IsPreconnected {s ∈ U | Order (fun z ↦ F s z - w) x 1} := by
  have u := l.only_of_simple o h
  have c (s) (p : s ∈ U) : CutAt (Fiber F w) s x := by
    rw [← l.mark _ p]
    exact l.cut _ p x l.point (by rw [l.mark _ p]; exact l.value)
  have e : {s ∈ U | Order (fun z ↦ F s z - w) x 1} =
      {s ∈ U | OnlySheet (Fiber F w) s x} := by
    ext s
    exact ⟨fun m ↦ ⟨m.1,l.only_of_simple m.1 m.2⟩,fun m ↦
      ⟨m.1,l.transport_order k o u m.1 m.2 h⟩⟩
  rw [e]
  exact (only_sheet_region l.base k c o u).2.1

end
end MandelbrotArea.Periods.Parapuzzle
