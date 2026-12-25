module

public import MandelbrotArea.FatouOrbitIdentity
public import MandelbrotArea.FatouOrbitSeparator
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# No returning component when all periodic points repel
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

private lemma drift_bound (h : ‖x-y‖ ≤ 1/4 * ‖x‖)
    (m : ‖y*z-1‖ ≤ 1/8) : ‖x*z-1‖ ≤ 1/2 := by
  have r : ‖x-y‖ ≤ ‖y‖/3 := by linarith only [h,norm_sub_norm_le x y]
  have b : ‖y‖*‖z‖ ≤ 9/8 := by
    rw [← norm_mul]
    linarith only [norm_sub_norm_le (y*z) 1,m,norm_one (α:=ℂ)]
  rw [show x*z-1 = (x-y)*z+(y*z-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg z),b,m]

/-- A primitive of an approximate reciprocal gains at least a half in
real part along a sufficiently small step with slowly varying displacement. -/
private lemma drift {A : ℂ → ℂ} (d : Differentiable ℂ f) (n : f x ≠ x)
    (a : ∀ z, HasDerivAt A (g z) z)
    (v : ∀ z ∈ closedBall x (dist (f x) x), ‖deriv f z-1‖ ≤ 1/4)
    (b : ∀ z ∈ closedBall x (dist (f x) x), ‖(f z-z)*g z-1‖ ≤ 1/8) :
    (A x).re < (A (f x)).re := by
  let T := closedBall x (dist (f x) x)
  have cv : Convex ℝ T := convex_closedBall _ _
  have p : x ∈ T := mem_closedBall_self dist_nonneg
  have w : f x ∈ T := mem_closedBall.mpr le_rfl
  have j (z) (h : z ∈ T) : ‖(f x-x)*g z-1‖ ≤ 1/2 := by
    refine drift_bound ?_ (b z h)
    have l := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ ((d y).hasDerivAt.sub (hasDerivAt_id' y)).hasDerivWithinAt)
      v h p
    have e : ‖x-z‖ ≤ ‖f x-x‖ := by
      rw [← dist_eq_norm,dist_comm,← dist_eq_norm]
      exact mem_closedBall.mp h
    exact l.trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have m := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (((a z).const_mul (f x-x)).sub (hasDerivAt_id' z)).hasDerivWithinAt)
    j p w
  change ‖(f x-x)*A (f x)-f x-((f x-x)*A x-x)‖ ≤ _ at m
  rw [show (f x-x)*A (f x)-f x-((f x-x)*A x-x) =
      (f x-x)*(A (f x)-A x-1) by ring,norm_mul,mul_comm (1/2:ℝ)] at m
  have e := le_of_mul_le_mul_left m (norm_pos_iff.mpr (sub_ne_zero.mpr n))
  rw [norm_sub_rev] at e
  have l := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re,Complex.one_re,Complex.sub_re] at l
  linarith

/-- A component of the interior of the filled Julia set cannot return
to itself when all cycles repel. This argument does not assume a disk
uniformization of the component. -/
public theorem no_periodic (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (d : 0 < q) : point c x q ∉ connectedComponentIn (interior (body c)) x := by
  intro v
  let U := connectedComponentIn (interior (body c)) x
  have g : IsPreconnected U := isPreconnected_connectedComponentIn
  have o : IsOpen U := isOpen_interior.connectedComponentIn
  have s : U ⊆ interior (body c) := connectedComponentIn_subset _ _
  have h : x ∈ U := mem_connectedComponentIn p
  have m : MapsTo ((quad c)^[q]) U U := by
    apply image_subset_iff.mp
    change (quad c)^[q] '' U ⊆ connectedComponentIn (interior (body c)) x
    rw [connectedComponentIn_eq v]
    refine (g.image _ (cont_point c q).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ h) ?_
    exact image_subset_iff.mpr fun _ t ↦ interior_forward (s t) q
  obtain ⟨S,k,r,t,w⟩ := compact_return a u p d m
  obtain ⟨ε,b,l⟩ := k.exists_cthickening_subset_open o r
  obtain ⟨i,j,z⟩ := near_identity u d o g s k r t w k.cthickening l b
  have ij := Nat.mul_pos d j
  obtain ⟨A,G,D,B⟩ := reciprocal_primitive u ij k.cthickening (l.trans s)
    (by norm_num : (0:ℝ) < 1/8)
  have e : Continuous A := continuous_iff_continuousAt.mpr fun y ↦ (D y).continuousAt
  obtain ⟨y,Y,N⟩ := k.exists_isMaxOn ⟨x,t⟩ (Complex.continuous_re.comp e).continuousOn
  have T : (quad c)^[q*i] y ∈ S := by rw [iterate_mul]; exact (w.iterate i) Y
  have L : closedBall y (dist ((quad c)^[q*i] y) y) ⊆ cthickening ε S :=
    (closedBall_subset_closedBall (z y (self_subset_cthickening _ Y)).1.le).trans
      (closedBall_subset_cthickening Y _)
  exact (drift (entire c _) (interior_aperiodic u (s (r Y)) ij) D
    (fun y h ↦ (z y (L h)).2.le) (fun y h ↦ B y (L h))).not_ge (N T)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
