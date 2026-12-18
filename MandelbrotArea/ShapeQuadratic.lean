module

public import MandelbrotArea.ShapeDisk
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
A scaled critical return with its first derivative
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

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma square (h : DeepLanding c n r B) (o : dist (quad c y) c < r)
    (u : 3*dist (quad c y) c ≤ ε*r) :
    ‖dyn c n * (quad c)^[n+1] y - (dyn c n * y)^2 - dyn c n * critical n c‖ ≤
        ε * ‖dyn c n * y‖^2 ∧
    ‖mulAt c y (n+1)-2*(dyn c n * y)‖ ≤ 2*ε*‖dyn c n*y‖ := by
  constructor
  · have s := slow_image h o u
    rw [quad,add_sub_cancel_right,norm_pow] at s
    rw [iterate_succ_apply,quad,
      show dyn c n * (quad c)^[n] (y^2+c) - (dyn c n * y)^2 - dyn c n * critical n c =
        dyn c n * ((quad c)^[n] (y^2+c) - critical n c - dyn c n*y^2) by ring,
      norm_mul,norm_mul]
    linarith only [mul_le_mul_of_nonneg_left s (norm_nonneg (dyn c n))]
  have e : mulAt c y (n+1) = mulAt c (quad c y) n * (2*y) :=
    (state c y (n+1)).2.unique ((state c (quad c y) n).2.comp y (quad_deriv c y))
  rw [e,show mulAt c (quad c y) n * (2*y) - 2*(dyn c n*y) =
    (mulAt c (quad c y) n - dyn c n) * (2*y) by ring,norm_mul,norm_mul,norm_mul,
    Complex.norm_two]
  linarith only [mul_le_mul_of_nonneg_right (slow_deriv h o u) (norm_nonneg y)]

public lemma landing (m : 0 < ‖dyn c n‖) (p : 0 < T)
    (v : ‖dyn c (n+1)‖ ≤ 2*T)
    (s : ∀ i < n, 1000*T ≤ ‖critical i c‖ * ‖dyn c n‖) :
    DeepLanding c n (T/‖dyn c n‖^2) (T/‖dyn c n‖) := by
  refine ⟨by positivity,by positivity,by field_simp,?_,?_⟩
  · rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at v
    rw [le_div_iff₀ m]
    linarith only [v]
  intro i l
  rw [← mul_div_assoc,div_le_iff₀ m]
  exact s _ l

public theorem scaled (m : 0 < ‖dyn c n‖) (p : 0 < T) (d : 0 < ε)
    (v : ‖dyn c (n+1)‖ ≤ 2*T)
    (s : ∀ i < n, 1000*T ≤ ‖critical i c‖ * ‖dyn c n‖)
    (g : ‖dyn c n * y‖ ≤ L) (e : L^2 < T) (u : 3*L^2 ≤ ε*T) :
    ‖dyn c n * (quad c)^[n+1] y - (dyn c n * y)^2 - dyn c n * critical n c‖ ≤
        ε*L^2 ∧
    ‖mulAt c y (n+1)-2*(dyn c n * y)‖ ≤ 2*ε*L := by
  have a := landing m p v s
  have q := pow_le_pow_left₀ (norm_nonneg _) g 2
  have b : dist (quad c y) c * ‖dyn c n‖^2 ≤ L^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow,mul_comm,← mul_pow,← norm_mul]
    exact q
  have j := square (y:=y) (ε:=ε) a ((lt_div_iff₀ (by positivity)).mpr (b.trans_lt e))
    (by rw [← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith only [b,u])
  exact ⟨j.1.trans (mul_le_mul_of_nonneg_left q d.le),
    j.2.trans (mul_le_mul_of_nonneg_left g (by positivity))⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
