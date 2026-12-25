module

public import MandelbrotArea.LittleBoundaryPoint
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Pointwise fixation of the Julia set by an exterior self-conjugacy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

@[expose] public def lift (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  Julia.coord c (f (external c z))

public lemma lift_maps (h : c ∈ M) (m : MapsTo f (body c)ᶜ (body c)ᶜ) :
    MapsTo (lift c f) ann ann :=
  fun _ v ↦ parameter h (m (exterior h v))

public lemma lift_continuous (h : c ∈ M) (d : Continuous f)
    (m : MapsTo f (body c)ᶜ (body c)ᶜ) : ContinuousOn (lift c f) ann := by
  intro z v
  exact ((coord_cont h (m (exterior h v))).comp (f:=fun y ↦ f (external c y))
    (d.continuousAt.comp (external_cont h v.1 v.2))).continuousWithinAt

public lemma lift_offset (h : c ∈ M) (m : MapsTo f (body c)ᶜ (body c)ᶜ)
    (k : ∀ z, ‖f z-z‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ann, ‖(lift c f z)⁻¹-z⁻¹‖ ≤ C := by
  obtain ⟨D,p,u⟩ := offset h
  have b : 0 ≤ B := (norm_nonneg _).trans (k 0)
  refine ⟨D+(B+D),by positivity,fun z i ↦ ?_⟩
  have e := u _ (lift_maps h m i)
  rw [lift,invert h (m (exterior h i)),norm_sub_rev] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add e
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (k _) (u z i))))

public lemma ratio (s : MapsTo f ann ann) (a : ContinuousOn f ann)
    (b : 0 < B) (k : ∀ z ∈ ann, ‖(f z)⁻¹-z⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, DiskIndex.Logged g (ball 0 1) ∧ ∀ z ∈ ann, g z = z / f z := by
  let g := fun z ↦ 1 + z*((f z)⁻¹-z⁻¹)
  have l : g 0 = 1 := by simp [g]
  have c : ContinuousAt g 0 := by
    apply continuous_zero b l
    intro z v
    unfold g
    rw [add_sub_cancel_left,norm_mul]
    exact mul_le_mul_of_nonneg_left (k z v) (norm_nonneg _)
  have e (z) (v : z ∈ ann) : g z = z / f z := by
    have j := norm_pos_iff.mp v.1
    simp only [g,mul_sub,mul_inv_cancel₀ j,div_eq_mul_inv]
    ring
  have j : ContinuousOn g ann :=
    (continuousOn_id.div a (fun _ i ↦ norm_pos_iff.mp (s i).1)).congr e
  refine ⟨g,DiskIndex.convex_log (convex_ball _ _) (mem_ball_self zero_lt_one) ?_ ?_,e⟩
  · intro z r
    by_cases t : z = 0
    · subst z; exact c.continuousWithinAt
    exact (j.continuousAt (Backward.Tube.Slice.open_ann.mem_nhds
      (show z ∈ ann from ⟨norm_pos_iff.mpr t,mem_ball_zero_iff.mp r⟩))).continuousWithinAt
  intro z r
  by_cases t : z = 0
  · rw [t,l]; exact one_ne_zero
  have v : z ∈ ann := ⟨norm_pos_iff.mpr t,mem_ball_zero_iff.mp r⟩
  rw [e z v]
  exact div_ne_zero t (norm_pos_iff.mp (s v).1)

public lemma lift_square (h : c ∈ M) (m : MapsTo f (body c)ᶜ (body c)ᶜ)
    (i : z ∈ ann) (k : f (quad c (external c z)) = quad c (f (external c z))) :
    lift c f (z^2) = (lift c f z)^2 := by
  have j (w) (v : w ∈ ann) : quad c (external c w) = external c (w^2) :=
    quad_external_of_ext v.1 (by rw [critical_height h]; exact v.2)
  have e : external c (lift c f z) = f (external c z) := invert h (m (exterior h i))
  have t := j _ (lift_maps h m i)
  rw [e] at t
  change Julia.coord c (f (external c (z^2))) = _
  rw [← j z i,k,t,Backward.Tube.Slice.inverse h (ann_square (lift_maps h m i))]

/-- A full-plane map of bounded displacement preserving the exterior
and commuting near the filled set fixes the Julia set pointwise. -/
public theorem fixes_frontier (h : c ∈ M) (d : Continuous f)
    (m : MapsTo f (body c)ᶜ (body c)ᶜ) (k : ∀ z, ‖f z-z‖ ≤ B)
    (o : IsOpen U) (u : body c ⊆ U) (q : ∀ z ∈ U, f (quad c z) = quad c (f z)) :
    ∀ x ∈ frontier (body c), f x = x := by
  obtain ⟨r,p,l,b⟩ := threshold h o u
  obtain ⟨D,y,v⟩ := lift_offset h m k
  have a := lift_continuous h d m
  have s := lift_maps h m
  obtain ⟨g,j,e⟩ := ratio s a y v
  have t (z) (i : z ∈ band r) : lift c f (z^2) = (lift c f z)^2 := by
    have w := band_sub p i
    apply lift_square h m w
    exact q _ (b _ (by rw [slice_value h w.1 w.2]; exact i.1))
  obtain ⟨C,g₀,g₁,w⟩ := controlled p l s a j e t
  intro x i
  apply fixed h i d m l g₀ g₁
  intro z r₀ r₁
  have v₀ : Julia.coord c z ∈ band r := by
    rw [band,mem_ofPred_eq,coord_norm]
    exact ⟨r₁,lt_of_le_of_ne (value_le _ _) (mt (Julia.body_iff h).mpr r₀)⟩
  simpa only [lift,invert h r₀] using w _ v₀

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
