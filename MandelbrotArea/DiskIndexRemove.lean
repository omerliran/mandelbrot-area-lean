module

public import MandelbrotArea.DiskIndexPerturb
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
/-!
# Filling the quotient at a single isolated zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- Extend the logarithm, then exponentiate. The extension is nonzero everywhere. -/
public lemma Logged.fill (v : Logged f S) (k : IsClosed S) :
    ∃ g : ℂ → ℂ, Continuous g ∧ (∀ z, g z ≠ 0) ∧ EqOn g f S := by
  let _ : TietzeExtension.{0,0} ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨L,d,e⟩ := v
  let F : C(S,ℂ) := ⟨S.domRestrict L,continuousOn_iff_continuous_domRestrict.mp d⟩
  obtain ⟨G,b⟩ := F.exists_restrict_eq k
  refine ⟨Complex.exp ∘ G,Complex.continuous_exp.comp G.continuous,
    fun _ ↦ Complex.exp_ne_zero _,fun z h ↦ ?_⟩
  have q : G z = L z := DFunLike.congr_fun b ⟨z,h⟩
  exact (congrArg Complex.exp q).trans (e _ h)

private lemma fill_quotient (k : IsClosed S) (c : ContinuousOn f S)
    (l : Power f x n (sphere x r)) (p : 0 < r) :
    ∃ g : ℂ → ℂ, ContinuousOn g S ∧
      (∀ z, dist z x ≤ r → g z ≠ 0) ∧
      ∀ z, r ≤ dist z x → g z = f z / (z-x)^n := by
  obtain ⟨G,d,b,t⟩ := (l.log_quotient (fun _ h ↦ sphere_ne p h)).fill isClosed_sphere
  let g := fun z ↦ if dist z x ≤ r then G z else f z / (z-x)^n
  have u (z) (h : dist z x ≤ r) : g z = G z := ite_eq_left h
  have v (z) (h : r ≤ dist z x) : g z = f z / (z-x)^n := by
    rcases h.eq_or_lt with e|e
    · exact (u z e.ge).trans (t (mem_sphere.mpr e.symm))
    · exact ite_eq_right (not_le.mpr e)
  refine ⟨g,?_,fun z h ↦ (u z h).symm ▸ b z,v⟩
  let A := S ∩ closedBall x r
  let B := S ∩ {z | r ≤ dist z x}
  have a : ContinuousOn g A := d.continuousOn.congr (fun z h ↦ u z (mem_closedBall.mp h.2))
  have i (z) (h : z ∈ B) : (z-x)^n ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp (p.trans_le h.2)))
  have j : ContinuousOn g B := ((c.mono inter_subset_left).div
    ((continuousOn_id.sub continuousOn_const).pow n) i).congr (fun z h ↦ v z h.2)
  refine (a.union_of_isClosed j (k.inter isClosed_closedBall)
    (k.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))).mono ?_
  intro z h
  exact (le_total (dist z x) r).imp (fun e ↦ ⟨h,mem_closedBall.mpr e⟩) (fun e ↦ ⟨h,e⟩)

public lemma Order.divide (d : Order f y m) (i : y ≠ x)
    (u : g =ᶠ[𝓝 y] fun z ↦ f z / (z-x)^n) : Order g y m := by
  let h := fun z ↦ ((z-x)^n)⁻¹
  have a : ∀ᶠ z in 𝓝 y, ContinuousAt h z := by
    filter_upwards [continuousAt_id.eventually_ne i] with z b
    exact ((continuousAt_id.sub continuousAt_const).pow _).inv₀
      (pow_ne_zero _ (sub_ne_zero.mpr b))
  exact d.mul_unit (h:=h) (by simpa only [h,div_eq_mul_inv] using u) a
    (inv_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr i)))

/-- Remove an isolated zero. Its contribution is retained on the outer
circle. All other local indices are unchanged. -/
public theorem Order.remove (c : ContinuousOn f (closedBall a R)) (b : x ∈ ball a R)
    (d : Order f x n) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall a R) ∧
      (∀ z ∈ sphere a R, f z = (z-x)^n * g z) ∧
      (∀ z, g z = 0 → f z = 0 ∧ z ≠ x) ∧
      ∀ y, y ≠ x → ∀ m, Order f y m → Order g y m := by
  obtain ⟨_,r,p,v⟩ := d
  obtain ⟨ρ,q,w⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds b) (closedBall_mem_nhds x p))
  let t := min r ρ
  have j : 0 < t := lt_min p q
  have u : closedBall x t ⊆ ball a R := (closedBall_subset_closedBall
    (min_le_right r ρ)).trans (w.trans inter_subset_left)
  have l : Power f x n (sphere x t) := v.mono (fun z hz ↦
    ⟨mem_closedBall.mpr ((mem_sphere.mp hz).trans_le (min_le_left _ _)),sphere_ne j hz⟩)
  obtain ⟨g,h,e,k⟩ := fill_quotient isClosed_closedBall c l j
  refine ⟨g,h,?_,?_,?_⟩
  · intro z hz
    have o : t < dist z x := lt_of_not_ge (fun m ↦
      (mem_ball.mp (u (mem_closedBall.mpr m))).ne (mem_sphere.mp hz))
    rw [k z o.le,mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp (j.trans o))))]
  · intro z hz
    have o : t < dist z x := lt_of_not_ge (fun m ↦ e _ m hz)
    have w := dist_pos.mp (j.trans o)
    rw [k z o.le,div_eq_zero_iff] at hz
    exact ⟨hz.resolve_right (pow_ne_zero _ (sub_ne_zero.mpr w)),w⟩
  intro y hy m i
  have o : t < dist y x := by
    by_contra! s
    exact v.nonzero ⟨mem_closedBall.mpr (s.trans (min_le_left _ _)),hy⟩ hy i.1
  apply i.divide (n:=n) hy
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (Ioi_mem_nhds o)] with z vz
  exact k z (le_of_lt vz)

/-- The index on the outside equals the sum of the local indices at
the zeros. The map need only be continuous on the closed disk. -/
public theorem power_sum (p : 0 < R) (c : ContinuousOn f (closedBall a R))
    (s : Finset ℂ) (d : ℂ → ℕ)
    (b : ∀ x ∈ s, x ∈ ball a R)
    (z : ∀ x ∈ closedBall a R, f x = 0 → x ∈ s)
    (v : ∀ x ∈ s, Order f x (d x)) :
    Power f a (∑ x ∈ s, d x) (sphere a R) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty,power_zero]
    exact (convex_log (convex_closedBall _ _) (mem_closedBall_self p.le) c
      (fun y h e ↦ Finset.notMem_empty y (z y h e))).mono sphere_subset_closedBall
  | @insert x s o ih =>
    have k := b x (Finset.mem_insert_self x s)
    obtain ⟨g,h,l,m,u⟩ := (v x (Finset.mem_insert_self x s)).remove c k
    have j (y) (w : y ∈ s) : y ∈ insert x s := Finset.mem_insert.mpr (.inr w)
    have q := ih h (fun y w ↦ b _ (j y w)) (fun y w e ↦
      (Finset.mem_insert.mp (z y w (m y e).1)).resolve_left (m y e).2)
      (fun y w ↦ u y (by rintro rfl; exact o w) _ (v _ (j y w)))
    have i := (power_shift k).pow (d x)
    rw [one_mul] at i
    rw [Finset.sum_insert o]
    exact (i.mul q).congr (fun y w ↦ (l _ w).symm)

/-- A nonzero winding forces a zero strictly inside the disk. -/
public lemma Power.exists_root (l : Power f x n (sphere x r))
    (p : 0 < r) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∃ z ∈ ball x r, f z = 0 := by
  by_contra! o
  have u (z) (h : z ∈ closedBall x r) : f z ≠ 0 := by
    rcases (mem_closedBall.mp h).eq_or_lt with e|e
    · exact l.nonzero (mem_sphere.mpr e) (dist_pos.mp (p.trans_eq e.symm))
    exact o z (mem_ball.mpr e)
  have s : Power f x 0 (sphere x r) := power_zero.mpr
    ((convex_log (convex_closedBall _ _) (mem_closedBall_self p.le) c u).mono
      sphere_subset_closedBall)
  exact q.ne (s.unique l p)

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
