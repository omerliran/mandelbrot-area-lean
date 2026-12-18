module

public import MandelbrotArea.OneRootDistance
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
Connected components of derivative sublevel sets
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

public theorem component_edge (c : Continuous F)
    (w : y ∈ frontier (connectedComponentIn {x | ‖F x‖ < L} a)) :
    ‖F y‖ = L := by
  let U := {x | ‖F x‖ < L}
  have o : IsOpen U := isOpen_lt c.norm continuous_const
  have f : connectedComponentIn U a ⊆ {x | ‖F x‖ ≤ L} :=
    fun x t ↦ (show ‖F x‖ < L from connectedComponentIn_subset U a t).le
  have e := closure_minimal f (isClosed_le c.norm continuous_const) w.1
  refine le_antisymm e (le_of_not_gt fun t ↦ ?_)
  have v : y ∈ connectedComponentIn U y := mem_connectedComponentIn t
  obtain ⟨x,h,g⟩ := mem_closure_iff.mp w.1 (connectedComponentIn U y)
    o.connectedComponentIn v
  apply w.2
  rw [o.connectedComponentIn.interior_eq,connectedComponentIn_eq g,← connectedComponentIn_eq h]
  exact v

public lemma far (u : 2 ≤ ‖x‖) (i : ℕ) : ‖x‖ ≤ ‖critical i x‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have a := norm_sub_norm_le ((critical i x)^2) (-x)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at a
    rw [critical]
    nlinarith only [u,ih,a]

public lemma far_deriv (u : 2 ≤ ‖x‖) (p : 0 < n) : ‖x‖ ≤ ‖dyn x n‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have y (j) : 1 ≤ ‖dyn x j‖ := by
    induction j with
    | zero => exact norm_one.ge
    | succ j ih =>
      rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [u,far u j]) ih
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  exact le_trans (by linarith only [u,far u m] : ‖x‖ ≤ 2*‖critical m x‖)
    (le_mul_of_one_le_right (by positivity) (y m))

@[expose] public def piece (c : ℂ) (n : ℕ) (L : ℝ) :=
  connectedComponentIn {x | ‖dyn x n‖ < L} c

public lemma piece_mem (u : ‖dyn c n‖ < L) : c ∈ piece c n L := mem_connectedComponentIn u

public lemma piece_lt (v : x ∈ piece c n L) : ‖dyn x n‖ < L :=
  connectedComponentIn_subset {z | ‖dyn z n‖ < L} c v

public theorem region (c : ℂ) (p : 0 < n) (u : 0 < L) :
    Region (piece c n L) (fun z ↦ dyn z n) L := by
  have t : Continuous (fun z ↦ dyn z n) :=
    continuous_iff_continuousAt.mpr fun z ↦ (dyn_analytic z n).continuousAt
  refine ⟨u,(isOpen_lt t.norm continuous_const).connectedComponentIn,?_,
    fun _ _ ↦ dyn_analytic _ n,fun _ ↦ component_edge t⟩
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max 2 L,?_⟩
  intro x h
  rcases le_total ‖x‖ 2 with l|l
  · exact l.trans (le_max_left _ _)
  exact ((far_deriv l p).trans (piece_lt h).le).trans (le_max_right _ _)

public theorem root (p : 0 < n) (t : ‖dyn c n‖ < L) :
    ∃ x ∈ piece c n L, dyn x n = 0 := by
  have v := (norm_nonneg _).trans_lt t
  exact (region c p v).reaches (piece_mem t) (y:=0) (by simp [t])

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
