module

public import MandelbrotArea.FirstContact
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
An unconditional alternative between uniqueness and a simultaneous small derivative at an earlier return.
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

@[expose] public def encounter (c : ℂ) (n : ℕ) (L T : ℝ) :=
  ∃ x ∈ piece c (n+1) L, ∃ i < n,
    (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
    (dyn x (n+1) = 0 ∨ productAt n i x = 1000*T) ∧
    productAt n i x ≤ 1000*T ∧
    ‖dyn x (i+1)‖ ≤ 16000*T

public lemma root_low (t : a ∈ piece c (n+1) L) (z : dyn a (n+1) = 0)
    (l : j < n) (u : productAt n j a ≤ 1000*T) :
    ∃ x ∈ piece c (n+1) L, ∃ i < n, (∀ k < n, ‖critical i x‖ ≤ ‖critical k x‖) ∧
      dyn x (n+1) = 0 ∧ productAt n i x ≤ 1000*T ∧ ‖dyn x (i+1)‖ ≤ 16000*T := by
  obtain ⟨i,p,v⟩ := (Finset.range n).exists_min_image (fun i ↦ ‖critical i a‖)
    ⟨j,Finset.mem_range.mpr l⟩
  have h (k) (b : k < n) := v k (Finset.mem_range.mpr b)
  have e : productAt n i a ≤ 1000*T :=
    (mul_le_mul_of_nonneg_right (h j l) (norm_nonneg _)).trans u
  have y := Finset.mem_range.mp p
  refine ⟨a,t,i,y,h,z,e,?_⟩
  by_cases d : critical i a = 0
  · simp only [productAt,d,norm_zero,zero_mul] at e
    rw [dyn_succ,d,mul_zero,zero_mul,norm_zero]
    linarith only [e]
  have w (k) (g : k < n) : critical k a ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr d).trans_le (h k g))
  rw [dyn_succ] at z
  have b := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (dyn_before_return w))).resolve_left two_ne_zero
  have m := minimum_low y e h (by rw [b,norm_zero,mul_zero]; exact norm_nonneg _)
  linarith only [m]

public theorem earlier (d : ‖dyn c (n+1)‖ < L) (u : 1 ≤ T) (v : 2*L ≤ T)
    (w : ¬isolated c n L) : encounter c n L T := by
  have p : 0 < L := lt_of_le_of_lt (norm_nonneg _) d
  have q (x) (t : x ∈ piece c (n+1) L) : 2 * ‖dyn x (n+1)‖ < T :=
    (mul_lt_mul_of_pos_left (piece_lt t) (by norm_num : (0:ℝ)<2)).trans_le v
  have s : ¬∀ x ∈ piece c (n+1) L, ∀ i < n, 1000*T ≤ productAt n i x :=
    fun f ↦ w (isolation p (fun x t ↦ (⟨u,q x t,f x t⟩ : Depth x n T)))
  push Not at s
  obtain ⟨b,r,j,k,f⟩ := s
  obtain ⟨a,t,z⟩ := root (Nat.succ_pos _) d
  by_cases y : ∀ i < n, 1000*T ≤ productAt n i a
  · obtain ⟨x,g,h,i,l,e⟩ := crossing isPreconnected_connectedComponentIn t r y k f.le
    have m : 0 < ‖dyn x n‖ := (show Depth x n T from ⟨u,q x g,h⟩).nonzero
    have s (k) (b : k < n) : ‖critical i x‖ ≤ ‖critical k x‖ :=
      le_of_mul_le_mul_right (e.le.trans (h k b)) m
    have a := q x g
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at a
    have b : 2*‖critical n x‖ ≤ ‖critical i x‖ := by
      apply le_of_mul_le_mul_right _ m
      unfold productAt at e
      linarith only [a,e,u]
    exact ⟨x,g,i,l,s,.inr e,e.le,by linarith only [minimum_low l e.le s b]⟩
  push Not at y
  obtain ⟨i,l,m⟩ := y
  obtain ⟨x,o,j,w,h,b,y,f⟩ := root_low t z l m.le
  exact ⟨x,o,j,w,h,.inl b,y,f⟩

public theorem alternative (a : 0 < A) (v : ‖dyn c (n+1)‖ ≤ A) :
    (∃ H : ↑components, period H = n+1 ∧ (central H).val ∈ piece c (n+1) (32*A) ∧
      dist c (central H).val * jac H ≤ 2*‖dyn c (n+1)‖) ∨
    encounter c n (32*A) (64*A+1) := by
  by_cases w : isolated c n (32*A)
  · exact .inl (inner_control (by linarith only [a,v]) w)
  exact .inr (earlier (by linarith only [a,v]) (by linarith only [a]) (by linarith) w)

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
