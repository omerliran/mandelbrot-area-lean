module

public import MandelbrotArea.RepeatedPass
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
Uniform center derivative estimate from three later returns

The Wronskian at the center is exactly the cube of the multiplier
derivative. There is no bound on the number of centers of period p in
the disk.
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

open ReturnRatio Schottky

public lemma shift_one (z : critical n a = 0) : shiftRatio n a = 1 := by
  rw [shiftRatio,at_zero z,at_zero z,div_one,one_pow]

public lemma NoNew.relation (t : NoNew a R n) (u : Pull a R n g) (z : critical n a = 0) :
    Cartan.Relation (pass n g 2) (shiftRatio n) (fun x ↦ pass n g 1 x * shiftRatio n x) a R := by
  have v (x) (l : x ∈ ball a R) : ratio n 1 x ≠ 0 := t.ratio_ne l (by decide : 0 ≤ 2)
  have w (x) (l : x ∈ ball a R) : shiftRatio n x ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (t.ratio_ne l (by decide : 1 ≤ 2)) (v x l))
  refine ⟨fun _ h ↦ pass_analytic u h 2,fun _ h ↦ shift_analytic (v _ h),
    fun _ h ↦ (pass_analytic u h 1).mul (shift_analytic (v _ h)),
    ⟨pass_one z _ _,shift_one z,by rw [pass_one z,shift_one z,one_mul]⟩,
    fun _ h ↦ ⟨t.pass_ne u h le_rfl,w _ h,mul_ne_zero
      (t.pass_ne u h (by decide : 1 ≤ 2)) (w _ h)⟩,?_⟩
  intro x m
  rw [pass,pass,shiftRatio,div_pow]
  field_simp [v x m]
  ring

public theorem pass_wr (u : Pull b R n g) (v : a ∈ ball b R) (e : g a = a)
    (z : critical n a = 0) :
    Cartan.wr (pass n g 2) (shiftRatio n) a = centerDerivative a n ^ 3 := by
  rw [Cartan.wr,(shift_jet z).1,(shift_jet z).2,mul_zero,sub_zero]
  linear_combination centerDerivative a n ^ 2 * (pass_slope u v e z 2)

@[expose] public def fourCost := 6 * Cartan.jetCost 1200

public lemma fourCost_pos : 0 < fourCost := by
  unfold fourCost Cartan.jetCost
  positivity

public theorem fourth_gap (p : 0 < R) (s : clear a R n)
    (z : critical n a = 0) (t : NoNew a R n) :
    R*‖centerDerivative a n‖ ≤ fourCost := by
  obtain ⟨g,u,b⟩ := moving s le_rfl ((critical_eq n a).symm.trans z) p
  have h := (t.relation u z).scale p
  rw [pass_wr u (mem_ball_self p) b z,norm_pow,Cartan.limitCost] at h
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) fourCost_pos.le
  have k : 0 ≤ Cartan.jetCost 1200 ^ 3 :=
    pow_nonneg (zero_le_one.trans (Cartan.jetCost_one (by norm_num))) _
  unfold fourCost
  linarith only [h,k]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
