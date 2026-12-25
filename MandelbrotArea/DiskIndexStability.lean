module

public import MandelbrotArea.DiskIndexCount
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
# Index stability under variation of parameters and targets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {α : Type} [TopologicalSpace α] {s : α} {F : α → ℂ → ℂ}

public lemma tube (k : IsCompact S) {P : α → ℂ → Prop}
    (h : ∀ y ∈ S, ∀ᶠ p : α × ℂ in 𝓝 (s,y), P p.1 p.2) :
    ∀ᶠ t in 𝓝 s, ∀ y ∈ S, P t y := by
  let V := {p : α × ℂ | P p.1 p.2}
  have u : {s} ×ˢ S ⊆ interior V := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl : x = s := hx
    exact mem_interior_iff_mem_nhds.mpr (h _ hy)
  obtain ⟨A,B,o,_,a,b,v⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior u
  filter_upwards [o.mem_nhds (a (mem_singleton s))] with t m
  exact fun y e ↦ (interior_subset (s:=V)) (v (show (t,y) ∈ A ×ˢ B from ⟨m,b e⟩))

/-- The index on a circle missing zero is stable under small changes
of a continuous parameter. -/
public lemma Power.stable (l : Power (F s) x n (sphere x r)) (p : 0 < r)
    (c : ∀ z ∈ sphere x r, ContinuousAt (uncurry F) (s,z))
    (d : ∀ᶠ t in 𝓝 s, ContinuousOn (F t) (sphere x r)) :
    ∀ᶠ t in 𝓝 s, Power (F t) x n (sphere x r) := by
  have h : ∀ᶠ t in 𝓝 s, ∀ y ∈ sphere x r, ‖F t y - F s y‖ < ‖F s y‖ := by
    refine tube (isCompact_sphere _ _) (fun z m ↦ ?_)
    have j : ContinuousAt (fun a : α × ℂ ↦ F s a.2) (s,z) :=
      (c _ m).comp (f:=fun a : α × ℂ ↦ (s,a.2)) (x:=(s,z))
        (continuousAt_const.prodMk_nhds continuousAt_snd)
    apply ((c z m).sub j).norm.eventually_lt j.norm
    simpa [uncurry] using norm_pos_iff.mpr (l.nonzero m (sphere_ne p m))
  exact (d.and h).mono (fun _ m ↦ l.perturb m.1 m.2)

public lemma nearby_inequality (k : IsCompact S) (c : ContinuousOn f S)
    (h : ∀ z ∈ S, f z ≠ w) :
    ∀ᶠ v in 𝓝 w, ∀ z ∈ S, ‖(f z - v) - (f z - w)‖ < ‖f z - w‖ := by
  rcases S.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨a,b,u⟩ := k.exists_isMinOn e (c.sub (continuousOn_const (c:=w))).norm
  have j := norm_pos_iff.mpr (sub_ne_zero.mpr (h a b))
  filter_upwards [ball_mem_nhds w j] with v m z d
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
  exact (mem_ball.mp m).trans_le (u d)

public lemma Power.nearby (l : Power (fun z ↦ f z - w) x n (sphere x r))
    (p : 0 < r) (c : ContinuousOn f (sphere x r)) :
    ∀ᶠ v in 𝓝 w, Power (fun z ↦ f z - v) x n (sphere x r) := by
  filter_upwards [nearby_inequality (isCompact_sphere _ _) c
    (fun _ m ↦ sub_ne_zero.mp (l.nonzero m (sphere_ne p m)))] with v h
  exact l.perturb (c.sub continuousOn_const) h

public lemma Power.of_nearby (p : 0 < r) (c : ContinuousOn f (sphere x r))
    (h : ∀ z ∈ sphere x r, f z ≠ w) :
    ∀ᶠ v in 𝓝 w, ∀ n, Power (fun z ↦ f z - v) x n (sphere x r) →
      Power (fun z ↦ f z - w) x n (sphere x r) := by
  filter_upwards [nearby_inequality (isCompact_sphere _ _) c h] with v u n l
  have b (z) (e : z ∈ sphere x r) : f z - w ≠ 0 := sub_ne_zero.mpr (h z e)
  have a : Logged (fun z ↦ (f z-v)/(f z-w)) (sphere x r) := by
    refine small_log ((c.sub continuousOn_const).div (c.sub continuousOn_const) b)
      (fun z m ↦ ?_)
    rw [div_sub_one (b z m),norm_div,div_lt_one (norm_pos_iff.mpr (b z m))]
    exact u z m
  refine (l.mul_logged a.inv).congr (fun z m ↦ ?_)
  dsimp only
  rw [inv_div,mul_div_cancel₀ _ (l.nonzero m (sphere_ne p m))]

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
