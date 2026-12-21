module

public import MandelbrotArea.FaberPullDensityAvoid
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A point with both density and repeated inverse disks must be interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods (ThickAt thick_ae)
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public lemma local_avoid (a : c ∈ M) (e : x ∈ body c) (u : x ∉ interior (body c))
    (t : ThickAt (body c) x) (p : 0 < R) (b : R ≤ 1) (y : ℂ) :
    ∃ V ∈ 𝓝 y, ∀ᶠ n in atTop, Good c n x R → (quad c)^[n] x ∉ V := by
  by_cases l : y ∈ interior (body c)
  · exact ⟨_,isOpen_interior.mem_nhds l,
      Eventually.of_forall fun n _ ↦ outside_forward a u n⟩
  have j : ¬ ball y (R/4) ⊆ body c :=
    fun i ↦ l (mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (ball_mem_nhds y (by positivity)) i))
  obtain ⟨z,k,w⟩ := Set.not_subset.mp j
  obtain ⟨r,d,q⟩ := Metric.isOpen_iff.mp (body_compact a).isClosed.isOpen_compl z w
  refine ⟨ball y (R/4),ball_mem_nhds _ (by positivity),?_⟩
  have h := avoid a e u t b (lt_min d (half_pos p)) (min_le_right r (R/2))
    ((ball_subset_ball (min_le_left _ _)).trans q)
  filter_upwards [h] with n h' f m
  linarith only [h' f,mem_ball.mp k,mem_ball.mp m,dist_triangle z y ((quad c)^[n] x),
    dist_comm y ((quad c)^[n] x)]

public theorem late (a : c ∈ M) (e : x ∈ body c) (u : x ∉ interior (body c))
    (t : ThickAt (body c) x) (p : 0 < R) (b : R ≤ 1) :
    ∀ᶠ n in atTop, ¬ Good c n x R := by
  have h : ∀ᶠ n in atTop, Good c n x R → (quad c)^[n] x ∉ body c := by
    apply (body_compact a).induction_on (p:=fun S ↦
      ∀ᶠ n in atTop, Good c n x R → (quad c)^[n] x ∉ S)
    · exact Eventually.of_forall fun _ _ ↦ notMem_empty _
    · exact fun _ _ d v ↦ v.mono fun _ l f m ↦ l f (d m)
    · intro s v d q
      filter_upwards [d,q] with n i j h' h
      exact h.elim (i h') (j h')
    intro y _
    obtain ⟨V,d,q⟩ := local_avoid a e u t p b y
    exact ⟨V,mem_nhdsWithin_of_mem_nhds d,q⟩
  exact h.mono fun n l f ↦ l f (forward e n)

public theorem thick_interior (a : c ∈ M) (e : x ∈ body c) (t : ThickAt (body c) x)
    (f : Frequent c x) : x ∈ interior (body c) := by
  by_contra u
  obtain ⟨R,p,j⟩ := f
  exact j (show ∀ᶠ n in atTop, ¬ Good c n x R from
    (late a e u t (lt_min p one_pos) (min_le_right R 1)).mono
      fun _ h v ↦ h (v.mono (min_le_left _ _)))
end
end MandelbrotArea.Faber.Pull
