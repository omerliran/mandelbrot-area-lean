module

public import MandelbrotArea.RayRetraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Empty interior and continuous square roots

Unbounded derivatives rule out open subsets of the filled set.
A retraction supplies a continuous square root for every global
continuous function that avoids zero on this compact set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma forward (m : x ∈ body c) (n : ℕ) : point c x n ∈ body c :=
  bounded.advance m n

public lemma interior_forward (m : x ∈ interior (body c)) (n : ℕ) :
    point c x n ∈ interior (body c) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    have o : IsOpenMap (quad c) :=
      (isOpenMap_add_right c).comp (Complex.isOpenQuotientMap_pow 2).isOpenMap
    rw [point_step]
    exact (interior_mono (image_subset_iff.mpr (show MapsTo (quad c) (body c) (body c)
      from fun _ h ↦ forward h 1))) (o.image_interior_subset _ (mem_image_of_mem _ ih))

public lemma interior_bound (m : x ∈ interior (body c)) :
    ∃ B : ℝ, ∀ i, ‖mulAt c x i‖ ≤ B := by
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp m)
  refine ⟨4/r,fun i ↦ ?_⟩
  have h : Differentiable ℂ ((quad c)^[i]) :=
    fun z ↦ (state _ _ _).2.differentiableAt
  have t : MapsTo ((quad c)^[i]) (ball x r) (closedBall ((quad c)^[i] x) 4) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    exact (add_le_add ((u hz) i) ((interior_subset m) i)).trans (by norm_num)
  have l := Complex.norm_deriv_le_div_of_mapsTo_ball h.differentiableOn t p
  rwa [(state _ _ _).2.deriv] at l

public lemma no_interior (h : ReturnJet.finiteCritical c) (e : c ∉ centers) :
    interior (body c) = ∅ := by
  have r (x : ℂ) (m : x ∈ interior (body c)) : ∃ i, point c x i = 0 := by
    by_contra! a
    obtain ⟨B,b⟩ := interior_bound m
    obtain ⟨i,u⟩ := (finite_active h e).unbounded (interior_subset m) a B
    exact u.not_ge (b _)
  refine eq_empty_of_forall_notMem fun x m ↦ ?_
  obtain ⟨i,t⟩ := r _ m
  have b := interior_forward m i
  rw [t] at b
  obtain ⟨j,l⟩ := r _ (interior_forward b 1)
  unfold point at l
  rw [← iterate_add_apply,zero_start] at l
  exact e ⟨_,l⟩

public lemma escape_dense (h : ReturnJet.finiteCritical c) (e : c ∉ centers) :
    Dense (body c)ᶜ := interior_eq_empty_iff_dense_compl.mp (no_interior h e)

public theorem Shrinking.square_root (h : Shrinking c)
    (u : Continuous f) (v : ∀ x ∈ body c, f x ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ x ∈ body c, g x ^ 2 = f x := by
  let F : C(ℂ,ℂ) := ⟨f ∘ retract c,u.comp (Shrinking.retract_cont h)⟩
  obtain ⟨z,d⟩ := IsAlgClosed.exists_pow_nat_eq (F 0) (by decide : 0 < 2)
  obtain ⟨G,⟨_,l⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜:=ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts F (a₀:=0) (e₀:=z) d (fun x ↦ v _ (Shrinking.retract_mem h x))
  refine ⟨G,G.continuous,fun x m ↦ ?_⟩
  have a : (G x)^2 = f (retract c x) := congrFun l x
  rwa [retract_self m] at a

public theorem square_root (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (u : Continuous f) (v : ∀ x ∈ body c, f x ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ x ∈ body c, g x ^ 2 = f x :=
  Shrinking.square_root (finite_shrinking h e) u v

end
end MandelbrotArea.Periods.Renorm.Julia
