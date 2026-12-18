module

public import MandelbrotArea.LocalCubicLapPower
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

/-!
# Detecting the attracting component from a single derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

open Surgery Punctures.Contacts

/-- This threshold depends only on the chosen initial fraction. -/
@[expose] public def Small (x : ℂ) (n q : ℕ) :=
  4096*(q:ℝ)^3*512^(16*q)*‖dyn x (n+1)‖ < 1

public lemma core (u : 0 < q) (j : Delayed x n q) (d : Small x n q) :
    ∃ (G : ↑components) (z p : ℂ) (m : ℕ), Dirichlet.g G z = x ∧
      Phase x p m ∧ mulAt x p (m+1) = z ∧ period G = m+1 ∧
      m ≤ n ∧ 512*‖z‖ < 1 := by
  have t : ¬Away x (n+1) 512 := fun h ↦ d.not_ge (h.lower (by norm_num) u j)
  unfold Away at t
  push Not at t
  obtain ⟨G,l,z,b,rfl,h⟩ := t
  obtain ⟨p,m,a,e,v⟩ := Shield.phase G b
  rw [v] at l
  exact ⟨G,z,p,m,rfl,a,e,v,Nat.le_of_succ_le_succ l,h⟩

public lemma nearby (s : c ∉ attracting) (G : ↑components) (t : 512*‖z‖ ≤ 1) :
    dist (Dirichlet.g G z) (central G).val ≤ 32*‖z‖*dist (Dirichlet.g G z) c := by
  let x := Dirichlet.g G z
  let a := (central G).val
  have h : dist x a ≤ 16*‖z‖*Edge.radius G := Margin.increment G (by linarith only [t])
  have v : Edge.radius G ≤ dist x a + dist x c :=
    (Edge.off s G).trans (by rw [dist_comm x a]; exact dist_triangle _ _ _)
  have l := mul_le_mul_of_nonneg_left v (norm_nonneg z)
  change dist x a ≤ 32*‖z‖*dist x c
  linarith only [h,l,mul_le_mul_of_nonneg_right t (dist_nonneg (x:=x) (y:=a)),
    dist_nonneg (x:=x) (y:=a)]

/-- The constant 32 does not depend on the comparison fraction.
The period restriction concerns the least positive residue. -/
public theorem detect (s : c ∉ attracting) (u : 0 < q) (j : Delayed x n q) (d : Small x n q)
    (e : critical n x ≠ 0) :
    ∃ (G : ↑components) (z : ℂ), Dirichlet.g G z = x ∧
      512*‖z‖ < 1 ∧ period G ≤ n+1 ∧ n+1 ≤ q*(n%period G+1) ∧
      ‖z‖^q ≤ 4096*(q:ℝ)^3*‖dyn x (n+1)‖ ∧
      dist x (central G).val ≤ 32*‖z‖*dist x c := by
  obtain ⟨G,z,p,m,y,a,b,v,l,t⟩ := core u j d
  have w : 512*‖mulAt x p (m+1)‖ ≤ 1 := by rw [b]; exact t.le
  have f := depth a u j w e
  rw [b] at f
  refine ⟨G,z,y,t,by rw [v]; omega,by rw [v]; exact residue a w j e,f,?_⟩
  rw [← y]
  exact nearby s G t.le

/-- Uniform control of the distance to the nearest center. -/
public theorem distance (s : c ∉ attracting) (u : 0 < q) (j : Delayed x n q) (d : Small x n q) :
    proximity x n ^ q ≤ (32 * dist x c)^q * (4096*(q:ℝ)^3*‖dyn x (n+1)‖) := by
  by_cases e : critical n x = 0
  · obtain ⟨G,v,l⟩ := LocalSize.hit e
    have h := (closest_spec x n).2 G (Nat.le_of_dvd (Nat.succ_pos _) l)
    have t : proximity x n ≤ 0 := by
      apply h.trans
      simp [v]
    have r : 0 ≤ proximity x n := dist_nonneg
    rw [t.antisymm r,zero_pow u.ne']
    positivity
  obtain ⟨G,z,_,_,v,_,h,t⟩ := detect s u j d e
  have y : proximity x n ≤ (32 * dist x c) * ‖z‖ :=
    ((closest_spec x n).2 G v).trans (by linarith only [t])
  apply (pow_le_pow_left₀ (show 0 ≤ proximity x n from dist_nonneg) y q).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
