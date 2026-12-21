module

public import MandelbrotArea.FaberPullInteriorImage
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
# Exclusion of interior and nullity of the filled Julia set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public theorem return_map {L : Ultrafilter ℕ} (b : (L : Filter ℕ) ≤ atTop)
    (a : Regular c) (u : AnalyticOnNhd ℂ f (interior (body c)))
    (t : ∀ z ∈ interior (body c),
      Tendsto (fun i ↦ (quad c)^[i] z) (L : Filter ℕ) (𝓝 (f z))) :
    ∃ g, AnalyticOnNhd ℂ g (interior (body c)) ∧ EqOn g id (f '' interior (body c)) ∧
      ∀ z ∈ interior (body c), g z = z → Returns c z := by
  choose G H B J using tail_limit L c
  obtain ⟨g,d,_,q,o⟩ := family L isOpen_interior H B
  refine ⟨g,d,?_,fun z v l ↦ two_limits (G:=G) b (fun j ↦ J j z v)
    (by simpa only [l] using q z v)⟩
  rintro _ ⟨x,v,rfl⟩
  have m := (interior_image a u t).2 (mem_image_of_mem f v)
  have e (j : ℕ) : G j ((quad c)^[j] x) = f x := by
    have r := J j _ (interior_forward v j)
    refine tendsto_nhds_unique r ((t x v).congr' ?_)
    filter_upwards [(eventually_ge_atTop j).filter_mono b] with i h
    change _ = (quad c)^[i-j] ((quad c)^[j] x)
    rw [← iterate_add_apply,Nat.sub_add_cancel h]
  exact tendsto_nhds_unique (o _ m _ (t _ v))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (e j).symm))

public theorem no_interior (a : Regular c) : interior (body c) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x h
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have b : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨f,u,_,t,_⟩ := family (U:=interior (body c)) (Y:=fun i ↦ (quad c)^[i]) L
    isOpen_interior (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ m ↦ interior_subset m _)
  obtain ⟨o,v⟩ := interior_image a u t
  obtain ⟨g,d,q,l⟩ := return_map b a u t
  have j := mem_image_of_mem f h
  have e := v j
  apply no_recurrent_component a e
  have s := connectedComponentIn_subset (interior (body c)) (f x)
  have w := (d.mono s).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    isPreconnected_connectedComponentIn (mem_connectedComponentIn e)
    (q.eventuallyEq_of_mem (o.mem_nhds j))
  exact fun z m ↦ l z (s m) (w m)

public theorem filled_null (a : Regular c) : volume (body c) = 0 := by
  rw [body_area a,no_interior a,measure_empty]

public theorem typical_null : ∀ᵐ θ ∂volume.restrict angles, volume (body (land θ)) = 0 :=
  typical.mono fun _ a ↦ filled_null a
end
end MandelbrotArea.Faber.Pull
