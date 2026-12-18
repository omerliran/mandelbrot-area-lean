module

public import MandelbrotArea.FoldCluster
public import MandelbrotArea.PreimageLogSpacing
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
Lower bounds on conformal radius when a chart contains a zero but its
center is separated from every zero.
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

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

public lemma inset (b : ‖w‖^n ≤ 1/2) :
    1 ≤ 2*(n:ℝ)*(1-‖w‖) := by
  have l := one_add_mul_le_pow (by linarith only [norm_nonneg w] : -2 ≤ ‖w‖-1) n
  rw [add_sub_cancel] at l
  linarith only [b,l]

@[expose] public def loss (m : ℕ) := (2*(2:ℝ)^m)^2

public lemma loss_one (m : ℕ) : 1 ≤ loss m := by
  unfold loss
  have u := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)
  exact one_le_pow₀ (by linarith : 1 ≤ 2*(2:ℝ)^m)

public lemma Chart.radius (h : Chart c c i (2*‖critical i c‖) k g)
    (p : 0 < ‖critical i c‖) (l : k ≤ m) (d : ∀ y, (quad c)^[i] y = 0 → r ≤ dist y c) :
    r ≤ loss m * ‖deriv g 0‖ := by
  obtain ⟨w,v,e,b⟩ := h.nearby
  rw [← critical_eq,mul_comm (2:ℝ),← div_div,div_self p.ne'] at b
  have f : 1 ≤ 2*(2:ℝ)^m*(1-‖w‖) := by
    have u := inset b
    push_cast at u
    exact u.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) l) (by norm_num))
      (sub_nonneg.mpr (mem_ball_zero_iff.mp v).le))
  have q := Univalent.growth h.ana h.inj (mem_ball_zero_iff.mp v)
  rw [h.base,← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos
    (sub_pos.mpr (mem_ball_zero_iff.mp v)))] at q
  have u := one_le_pow₀ f (n:=2)
  rw [mul_pow] at u
  have z : dist (g w) c * (1-‖w‖)^2 ≤ ‖deriv g 0‖ :=
    q.trans (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp v).le)
  apply (d _ e).trans
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (2*(2:ℝ)^m)),
    mul_le_mul_of_nonneg_left u (dist_nonneg (x:=g w) (y:=c))]

public theorem bounded (p : 0 < ‖critical i c‖) (s : Sparse c i (2*‖critical i c‖) m)
    (d : ∀ y, (quad c)^[i] y = 0 → r ≤ dist y c) (l : x ∈ ball c (r/(4*loss m))) :
    ‖(quad c)^[i] x‖ ≤ 2*‖critical i c‖ := by
  obtain ⟨J,t,g,h⟩ := chart (z:=c) (c:=c) (n:=i) (R:=2*‖critical i c‖) (by
    rw [← critical_eq]; linarith)
  have v := h.radius p (s J t) d
  have b : x ∈ g '' disk := by
    apply koebe_quarter h.ana h.inj
    rw [mem_ball,h.base]
    have q := mem_ball.mp l
    rw [lt_div_iff₀ (by have := loss_one m; linarith)] at q
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans (loss_one m))
    linarith only [v,q]
  obtain ⟨u,j,rfl⟩ := b
  exact (h.maps _ j).le

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
