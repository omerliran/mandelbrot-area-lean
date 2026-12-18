module

public import MandelbrotArea.SurgeryShellAccess
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Chord comparison for centers with small radial slack
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma segment (p : 0 < t) (k : 2*t ≤ d) (v : ‖z‖ = 1)
    (e : Cone.along H z d = c) (w : d-t/2 ≤ dist c a) :
    (d-t)*dist (central H).val a ≤ d*dist (Cone.along H z t) a := by
  have l : 0 < d-t := by linarith only [p,k]
  have b : 0 < d := by linarith only [p,k]
  have y := RayProduct.chord H a d t v
  rw [e] at y
  have x : (d-t)*dist (central H).val a ^ 2 ≤ d*dist (Cone.along H z t) a ^ 2 := by
    linarith only [y,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [p,k] : 0 ≤ d-t/2) w 2) p.le,
      pow_nonneg p.le 3]
  have f := mul_le_mul_of_nonneg_left x l.le
  exact le_of_sq_le_sq (by
    linarith only [f,mul_nonneg (mul_nonneg b.le p.le) (sq_nonneg (dist (Cone.along H z t) a))])
    (by positivity)

public lemma ratio (p : 0 < t) (k : 2*t ≤ d) (v : ‖z‖ = 1)
    (e : Cone.along H z d = c) (w : d-t/2 ≤ dist c a) :
    dist (central H).val a ≤ (1 + 4*t/dist c a) * dist (Cone.along H z t) a := by
  have b : 0 < d := by linarith only [p,k]
  have j : 0 < dist c a := by linarith only [p,k,w]
  have l := dist_nonneg (x:=Cone.along H z t) (y:=a)
  rcases le_total (dist c a) (2*d) with q|q
  · have g : dist (central H).val a ≤ (1 + 2*t/d)*dist (Cone.along H z t) a := by
      apply le_of_mul_le_mul_left _ (show 0 < d-t by linarith only [p,k])
      refine (segment p k v e w).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ l
      field_simp
      linarith only [mul_le_mul_of_nonneg_right k p.le]
    refine g.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) l)
    rw [div_le_div_iff₀ b j]
    linarith only [mul_le_mul_of_nonneg_left q p.le]
  have y := Cone.distance H v (by linarith only [p,k] : t ≤ d)
  rw [e] at y
  have z₀ := Cone.distance H v p.le
  rw [Cone.start,dist_comm,sub_zero] at z₀
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine (dist_triangle (central H).val (Cone.along H z t) a).trans ?_
  rw [z₀,add_comm,add_le_add_iff_left,le_div_iff₀ j]
  have f : dist c a ≤ 4 * dist (Cone.along H z t) a := by
    linarith only [q,p,l,y,dist_triangle c (Cone.along H z t) a]
  linarith only [mul_le_mul_of_nonneg_left f p.le]

end Shell

end
end MandelbrotArea.Periods.Surgery
