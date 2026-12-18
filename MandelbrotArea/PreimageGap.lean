module

public import MandelbrotArea.PreimageSlope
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
An unconditional shorter-period gap bound in terms of the nearest earlier preimage.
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

@[expose] public def gapConstant := 10^99 + 32*gapCost 4096

public lemma gap_pos : 0 < gapConstant := by
  unfold gapConstant
  have p := gapCost_pos 4096
  positivity

namespace Nearest
variable (found : Nearest a n r)
include found

public lemma positive_depth : 0 < n := by
  obtain ⟨_,⟨i,w,_⟩,_⟩ := found.attains
  exact (Nat.zero_le i).trans_lt w

public lemma anchor (o : 0 < R) (w : clear a R n) : ∃ g, Anchor a (R/2) n g := by
  have p : R ≤ ‖a‖ := by
    by_contra! y
    exact w 0 (by rwa [mem_ball,dist_zero_left]) 0 found.positive_depth rfl
  have b : ‖a‖ ≤ 2 :=
    (Transverse.Post.of_center found.first.hit found.first.earlier).bounded 0 (Nat.zero_le _)
  have k : clear a (R/2) n := fun _ t ↦ w _ (ball_subset_ball (by linarith : R/2 ≤ R) t)
  obtain ⟨g,u,e⟩ := moving k le_rfl ((critical_eq n a).symm.trans found.first.hit) (half_pos o)
  exact ⟨g,half_pos o,by linarith,k,u,e⟩

public theorem gap (o : 0 < R) (w : clear a R n) :
    R*‖centerDerivative a n‖ ≤ gapConstant*r*‖dyn a n‖^2 := by
  have p := mul_le_mul_of_nonneg_left found.floor (gapCost_pos 4096).le
  have q := mul_nonneg found.positive.le (sq_nonneg ‖dyn a n‖)
  have u := mul_nonneg (gapCost_pos 4096).le q
  unfold gapConstant
  rcases le_or_gt (R/2*‖centerDerivative a n‖) (gapCost 4096) with h|h
  · linarith only [p,q,h]
  obtain ⟨g,s⟩ := found.anchor o w
  obtain ⟨y,⟨i,l,z⟩,e⟩ := found.attains
  obtain ⟨Y,v,rfl⟩ := moving s.free l.le z s.pos
  have b := found.slope s h l v
  rw [e] at b
  linarith only [u,b,q]

public theorem any_gap (o : 0 < R) (w : clear a R n) (t : Earlier a n x) :
    R*‖centerDerivative a n‖ ≤ gapConstant * dist x a * ‖dyn a n‖^2 :=
  (found.gap o w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (found.minimum _ t) gap_pos.le) (sq_nonneg _))

end Nearest

public theorem earlier_gap (H : ↑components) (o : 0 < R)
    (w : clear (central H).val R (period H-1))
    (t : Earlier (central H) (period H-1) x) :
    R*jac H ≤ gapConstant * dist x (central H).val * ‖dyn (central H) (period H-1)‖^2 := by
  have m : 0 < period H-1 := by obtain ⟨_,u,_⟩ := t; omega
  obtain ⟨r,h⟩ := nearest_exists (central_hit H) m (before H (Dirichlet.center_in H))
  exact h.any_gap o w t

public theorem quadratic_gap (H : ↑components) (o : 0 < R)
    (w : clear (central H).val R (period H-1)) (t : i < period H-1) :
    R*jac H ≤ gapConstant * (‖critical i (central H)‖ * ‖dyn (central H) (period H-1)‖)^2 := by
  obtain ⟨r,h⟩ := nearest_exists (central_hit H) ((Nat.zero_le _).trans_lt t)
    (before H (Dirichlet.center_in H))
  rw [mul_pow,← mul_assoc]
  exact (h.gap o w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.lower t) gap_pos.le) (sq_nonneg _))

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
