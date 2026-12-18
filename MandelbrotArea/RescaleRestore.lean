module

public import MandelbrotArea.RescaleConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# Connecting the original marks away from all earlier punctures
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Growth.Grid Growth.Grid.Paint
variable {M η : ℝ} {P : ℂ → Prop}

/-- The two marks have been moved back to their original coordinates. -/
@[expose] public def Tube (c : ℂ) (U : Set ℂ) (K η d : ℝ) :=
  {z : ℂ | dist z c ≤ K*d ∧ ∀ x ∈ U, η*d ≤ dist z x}

@[expose] public def ChartLogs (c w : ℂ) (S U : Set ℂ) :=
  ∀ y ∈ U, ∃ x ∈ S, (1-exp x)*(y-c) = w-c

@[expose] public def coords (c w : ℂ) (z : ℂ) := c + (w-c)*z

public lemma change_dist (z x : ℂ) :
    dist (coords c w z) (coords c w x) = dist z x * dist w c := by
  rw [coords,coords,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    ← dist_eq_norm,← dist_eq_norm,mul_comm]

public lemma restore (y : w ≠ c)
    (l : ∀ δ : ℝ, 0 < δ →
      Crossing (accessible ((fun z ↦ (z-c)/(w-c)) '' U) A η) δ 0 1)
    (p : 0 < δ) : Crossing (Tube c U A η (dist w c)) (δ*dist w c) c w := by
  let V := (fun z ↦ (z-c)/(w-c)) '' U
  have s : MapsTo (coords c w) (accessible V A η) (Tube c U A η (dist w c)) := by
    intro z t
    constructor
    · have v := change_dist (c:=c) (w:=w) z 0
      simp only [coords,mul_zero,add_zero,dist_zero_right] at v
      exact v.trans_le (mul_le_mul_of_nonneg_right t.1 dist_nonneg)
    intro x u
    have k := change_dist (c:=c) (w:=w) z ((x-c)/(w-c))
    rw [show coords c w ((x-c)/(w-c)) = x by
      rw [coords,mul_div_cancel₀ _ (sub_ne_zero.mpr y),add_sub_cancel]] at k
    exact (mul_le_mul_of_nonneg_right (t.2 _ (mem_image_of_mem _ u)) dist_nonneg).trans_eq k.symm
  intro P a b
  have t : P (coords c w 1) :=
    l δ p (fun z ↦ P (coords c w z)) (by simpa [coords] using a)
      (fun z q x r e ↦ b _ (s q) _ (s r)
        ((change_dist z x).trans_le (mul_le_mul_of_nonneg_right e dist_nonneg)))
  simpa [coords] using t

public theorem path (M : ℝ) (v : 0 < ε) :
    ∃ K η : ℝ, 2 ≤ K ∧ 0 < η ∧
      ∀ {c w : ℂ} {S U}, w ≠ c → Coherent S M ε → ChartLogs c w S U →
        ∀ δ : ℝ, 0 < δ → Crossing (Tube c U K η (dist w c)) (δ*dist w c) c w := by
  obtain ⟨K,η,l,p,j⟩ := corridor M v
  refine ⟨K,η,l,p,?_⟩
  intro c w S U y s u _ p'
  apply restore y (j s _) p'
  rintro _ ⟨x,t,rfl⟩
  obtain ⟨z,m,d⟩ := u x t
  exact ⟨z,m,by rw [← mul_div_assoc,d,div_self (sub_ne_zero.mpr y)]⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
