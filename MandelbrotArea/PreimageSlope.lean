module

public import MandelbrotArea.PreimageBound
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
Slope control in terms of every earlier dynamical preimage.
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
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Nearest
variable (found : Nearest a n r) (s : Anchor a R n g)
    (high : gapCost 4096 < R*‖centerDerivative a n‖)
include found s high

public lemma maps (w : i < n) (u : Pull a R i Y) :
    MapsTo (Graphs.relative id g Y) (ball a (band R))
      (closedBall (Graphs.relative id g Y a) (10^75)) := by
  obtain ⟨_,e,k⟩ := found.displacement s high w u
  intro z b
  rw [e,mem_closedBall,dist_zero_right]
  exact k _ b

public lemma slope (w : i < n) (u : Pull a R i Y) :
    R*‖centerDerivative a n‖ ≤ 10^98 * dist (Y a) a * ‖dyn a n‖^2 := by
  have d := Complex.norm_deriv_le_div_of_mapsTo_ball
    (found.displacement s high w u).1.differentiableOn (found.maps s high w u) (band_pos s.pos)
  have y := mem_ball_self (x:=a) s.pos
  have k := (s.pull.ana a y).differentiableAt.hasDerivAt
  have f := ((u.ana a y).differentiableAt.hasDerivAt.fun_sub k)
  have m := sub_ne_zero.mpr (distinct s w u y)
  have v : deriv (Graphs.relative id g Y) a = (1-deriv g a)/(Y a - a) := by
    unfold Graphs.relative
    rw [(((hasDerivAt_id a).fun_sub k).fun_div f m).deriv,s.base,id_eq,sub_self,
      zero_mul,sub_zero,sq,← div_div]
    rw [s.base] at m
    rw [mul_div_cancel_right₀ _ m]
  rw [s.base] at m
  rw [v,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr m) (band_pos s.pos),← dist_eq_norm (Y a) a] at d
  have h := s.pull.crossing (k:=0) s.pos s.base (by simpa using s.free)
  simp only [Nat.zero_add,critical,deriv_id,show dyn a 0 = 1 from rfl,one_mul] at h
  rw [centerDerivative,h,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  unfold band safe at d
  linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ‖dyn a n‖),
    mul_nonneg (dist_nonneg (x:=Y a) (y:=a)) (sq_nonneg ‖dyn a n‖)]

public lemma movement (w : i < n) (u : Pull a R i Y) (b : x ∈ ball a (band R)) :
    R * dist x (g x) ≤ 10^97 * dist x a * dist (Y x) (g x) := by
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (found.displacement s high w u).1.differentiableOn (found.maps s high w u) b
  have t := safe_sub s.pos (ball_subset_ball (band_le s.pos) b)
  rw [(found.displacement s high w u).2.1,dist_zero_right,Graphs.relative,id_eq,norm_div,
    div_mul_eq_mul_div,div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct s w u t)))
      (band_pos s.pos),← dist_eq_norm,← dist_eq_norm] at d
  unfold band safe at d
  linarith only [d,mul_nonneg (dist_nonneg (x:=x) (y:=a)) (dist_nonneg (x:=Y x) (y:=g x))]

end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
