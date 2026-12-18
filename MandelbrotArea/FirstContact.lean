module

public import MandelbrotArea.DeepSublevel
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A first encounter with an earlier return along a connected parameter set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

variable {T : ℝ}

@[expose] public def productAt (n i : ℕ) (x : ℂ) := ‖critical i x‖ * ‖dyn x n‖

public lemma crossing (k : IsPreconnected U) (u : a ∈ U) (v : b ∈ U)
    (h : ∀ i < n, T ≤ productAt n i a) (l : j < n) (e : productAt n j b ≤ T) :
    ∃ x ∈ U, (∀ i < n, T ≤ productAt n i x) ∧ ∃ i < n, productAt n i x = T := by
  have w : (Finset.range n).Nonempty := ⟨j,Finset.mem_range.mpr l⟩
  let G x := (Finset.range n).inf' w (fun i ↦ productAt n i x)
  have c : Continuous G := by
    apply Continuous.finset_inf'_apply (f:=productAt n)
    intro i _
    have d : Continuous (fun t ↦ dyn t n) :=
      continuous_iff_continuousAt.mpr fun z ↦ (dyn_analytic z n).continuousAt
    exact (critical_entire i).continuous.norm.mul d.norm
  have y : G b ≤ T := (Finset.inf'_le (fun i ↦ productAt n i b)
    (Finset.mem_range.mpr l)).trans e
  have z : T ≤ G a := Finset.le_inf' w _ (fun i p ↦ h i (Finset.mem_range.mp p))
  obtain ⟨x,p,d⟩ := k.intermediate_value v u c.continuousOn (show T ∈ Icc (G b) (G a) from ⟨y,z⟩)
  obtain ⟨i,t,f⟩ := Finset.exists_mem_eq_inf' w (fun i ↦ productAt n i x)
  exact ⟨x,p,fun j s ↦ d.ge.trans (Finset.inf'_le (fun i ↦ productAt n i x)
    (Finset.mem_range.mpr s)),i,Finset.mem_range.mp t,f.symm.trans d⟩

public lemma minimum_slope (l : i < n) (o : 0 < ‖critical i x‖)
    (h : ∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖)
    (b : 2*‖critical n x‖ ≤ ‖critical i x‖) :
    ‖dyn x i‖ ≤ 8 * ‖dyn x n‖ := by
  have t : Isolated x n (‖critical i x‖/2) := by
    refine ⟨half_pos o,fun j w ↦ ?_⟩
    rw [dist_eq_norm]
    linarith only [b,h j w,norm_sub_norm_le (critical j x) (critical n x)]
  obtain ⟨g,u⟩ := t.pull l.le
  have v := u.quarter l
  rw [u.origin t.nonzero l.le,orbitRadius,div_le_iff₀ (norm_pos_iff.mpr t.nonzero)] at v
  apply le_of_mul_le_mul_left _ o
  linarith only [v]

public lemma minimum_low (l : i < n) (e : productAt n i x ≤ T)
    (h : ∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖)
    (b : 2*‖critical n x‖ ≤ ‖critical i x‖) :
    ‖dyn x (i+1)‖ ≤ 16*T := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  unfold productAt at e
  rcases (norm_nonneg (critical i x)).eq_or_lt with d|d
  · rw [← d,zero_mul] at e
    rw [← d,mul_zero,zero_mul]
    linarith only [e]
  linarith only [e,mul_le_mul_of_nonneg_left (minimum_slope l d h b)
    (norm_nonneg (critical i x))]

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
