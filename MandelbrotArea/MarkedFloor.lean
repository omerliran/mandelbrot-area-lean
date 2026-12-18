module

public import MandelbrotArea.MarkedControl
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# The phase floor depends only on the marks of the chosen branch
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

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

open Carve.Clearance

/-- Relative position tested only at forward images of the root. -/
@[expose] public def Close (c x : ℂ) (n : ℕ) (B : ℝ) :=
  ∀ i < n, dist x ((quad c)^[i+1] x) ≤ B * ‖(quad c)^[i] x‖^2

public lemma contact (x : ℂ) (n : ℕ) : Close x x n 1 := by
  intro i _
  rw [dist_comm,offset,one_mul]

public theorem Close.phase_floor (h : Close c x n B) (k : 1 ≤ B) (p : 0 < ε)
    (m : ε ≤ 1/2) (u : Outside c (n+1) ε) (e : (quad c)^[n] x = 0) :
    ε ≤ 10^121 * B * phaseValue c n x := by
  have t := one_pos.trans_le k
  have d : 0 < dist c x := dist_pos.mpr fun r ↦ no_return u p (Nat.lt_succ_self n)
    ((critical_eq _ _).trans (by rwa [← r] at e))
  let ρ := dist c x / (2*B)
  have a : 0 < ρ := by unfold ρ; positivity
  let R := Real.sqrt (ε*ρ/10^120)
  have r : 0 < R := by unfold R; positivity
  have f : 10^120*R^2 = ε*ρ := by unfold R; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < (2:ℕ))
  have l : quad c z = x := by rw [quad,w,sub_add_cancel]
  have b := square_phase n l
  have q : ‖z‖^2 = dist c x := by rw [dist_eq_norm]; exact b.1
  have s : Flight c z (n+1) R ρ ε := by
    refine ⟨r,a,m,f.le,u,by rw [iterate_succ_apply,l,e],?_⟩
    rintro (_|i) j
    · rw [iterate_zero_apply,q]
      exact div_le_self d.le (by linarith)
    rw [iterate_succ_apply,l]
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    have y := dist_triangle_left c x ((quad c)^[i+1] x)
    rw [offset,dist_comm ((quad c)^[i+1] x) x] at y
    linarith only [y,h _ (Nat.lt_of_succ_lt_succ j),
      mul_le_mul_of_nonneg_right k (sq_nonneg ‖(quad c)^[i] x‖)]
  have y := s.separates (y:=0) (.inl ⟨0,Nat.succ_pos n,rfl⟩)
  rw [dist_zero_right] at y
  have o := pow_le_pow_left₀ (by positivity) y 2
  rw [mul_pow _ ‖z‖,b.2,q] at o
  have j : ρ * (2*B) = dist c x := div_mul_cancel₀ _ (by positivity)
  have a' := congrArg (· * (2*B)) f
  rw [mul_assoc ε,j] at a'
  apply le_of_mul_le_mul_right _ d
  linarith only [a',mul_le_mul_of_nonneg_right o t.le,mul_nonneg (sq_nonneg R) t.le]

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
