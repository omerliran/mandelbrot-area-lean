module

public import MandelbrotArea.FaberPullInteriorReturns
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
# A uniform distance from zero for all recurrent interior orbits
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


public theorem near_min (a : Regular c) (s : Small c R) (v : x ∈ interior (body c))
    (h : Returns c x) (d : ‖x‖ < 2*R^2)
    (j : ∀ i : ℕ, R^2 ≤ ‖(quad c)^[i] x‖) : False := by
  have p := s.pos
  have l := s.size
  obtain ⟨n,b,k,y⟩ := h.late v (sq_pos_of_pos p) 1
  have t : ‖(quad c)^[n] x‖ ≤ R := by
    have u := dist_triangle ((quad c)^[n] x) x 0
    rw [dist_zero_right,dist_zero_right] at u
    nlinarith only [u,k,d,l,p]
  obtain ⟨f,g,m⟩ := clear_at_zero a s t (fun i _ ↦ lt_of_lt_of_le
    (by linarith only [sq_pos_of_pos p] : R^2/4 < R^2) (j i))
  have e : (0:ℂ) ∈ ball x (R/8) := by
    rw [mem_ball,dist_zero_left]
    nlinarith only [d,l,p]
  obtain ⟨z,w,q⟩ := return_cover g p m y e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact g.ne_zero w q

public lemma orbit_min (a : Regular c) (v : x ∈ interior (body c)) :
    ∃ t : ℝ, 0 < t ∧ (∀ i : ℕ, t ≤ ‖(quad c)^[i] x‖) ∧
      ∃ i : ℕ, ‖(quad c)^[i] x‖ < 2*t := by
  let f := fun i : ℕ ↦ ‖(quad c)^[i] x‖
  obtain ⟨ε,p,q⟩ := avoids a v
  have t : 0 < ⨅ i, f i := p.trans_le (le_ciInf q)
  have b : BddBelow (range f) := ⟨ε,forall_mem_range.mpr q⟩
  exact ⟨_,t,ciInf_le b,exists_lt_of_ciInf_lt (by linarith only [t] : (⨅ i, f i) < 2*⨅ i, f i)⟩

public theorem recurrent_gap (a : Regular c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ interior (body c), Returns c x →
      ∀ i : ℕ, ε ≤ ‖(quad c)^[i] x‖ := by
  obtain ⟨δ,b,l⟩ := a.small
  refine ⟨δ^2,sq_pos_of_pos b,fun x h e i ↦ ?_⟩
  obtain ⟨t,p,q,m,j⟩ := orbit_min a h
  refine le_trans ?_ (q i)
  by_contra! s
  have u := l _ (Real.sqrt_pos.mpr p) ((Real.sqrt_le_iff).mpr ⟨b.le,s.le⟩)
  apply near_min a u (interior_forward h m) (e.forward m)
  · rwa [Real.sq_sqrt p.le]
  intro k
  change _ ≤ ‖(quad c)^[k] ((quad c)^[m] x)‖
  rw [← iterate_add_apply,Real.sq_sqrt p.le]
  exact q _
end
end MandelbrotArea.Faber.Pull
