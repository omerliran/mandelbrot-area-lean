module

public import MandelbrotArea.ContactLower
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
Two contacts on one branch are separated by a fixed fraction of the clearance from shorter centers.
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

open Preimages

public lemma zero (v : Pull a R n g) (p : x ∈ ball a R) (k : g x = x) :
    critical n x = 0 := by
  rw [critical_eq]
  simpa only [k] using v.ends x p

public theorem separate (o : 0 < R) (w : clear a R n) (v : Pull a R n g)
    (k : g a = a) (l : g b = b) (e : b ≠ a) : R ≤ Preimages.cost 1 * dist b a := by
  have y := mem_ball_self (x:=a) o
  have s : FirstHit a n := ⟨zero v y k,w a y⟩
  by_contra! d
  have h : b ∈ ball a R := mem_ball.mpr
    ((le_mul_of_one_le_left dist_nonneg (cost_large le_rfl)).trans_lt d)
  have z := zero v h l
  have p : 0 < n := by
    by_contra! j
    have a := s.hit
    rw [Nat.eq_zero_of_le_zero j] at a z
    exact e (z.trans a.symm)
  obtain ⟨H,rfl,t⟩ := Sublevel.exact_center s
  obtain ⟨r,u⟩ := nearest_exists s p (by
    have m := before H (Dirichlet.center_in H)
    rwa [t,Nat.add_sub_cancel] at m)
  have j : 1 ≤ dist b (central H).val * (4*jac H) := by
    by_contra! l'
    have m := jac_pos H
    have a := (center_estimate H).1 (mem_ball.mpr
      ((lt_div_iff₀ (by positivity)).mpr l'))
    exact e (center_unique a (Dirichlet.center_in H) (by rwa [t,Nat.add_sub_cancel]) (central_hit H).hit)
  rw [jac,t,Nat.add_sub_cancel] at j
  have P : R ≤ ‖(central H).val‖ := by
    by_contra! y
    exact w 0 (by rwa [mem_ball,dist_zero_left]) 0 p rfl
  have f : ‖(central H).val‖ ≤ 2 :=
    (Transverse.Post.of_center s.hit s.earlier).bounded 0 (Nat.zero_le _)
  have q := ball_subset_ball (x:=(central H).val) (by linarith : R/2 ≤ R)
  have T : Anchor (central H) (R/2) n g :=
    ⟨half_pos o,by linarith,fun _ h ↦ w _ (q h),⟨v.ana.mono q,fun _ h ↦ v.ends _ (q h)⟩,k⟩
  have m := dist_pos.mpr e
  have a := gapCost_pos 4096
  unfold Preimages.cost at d
  have high : gapCost 4096 < R/2*‖centerDerivative (central H) n‖ := by
    have y : 8*gapCost 4096*dist b (central H).val < R := by linarith only [d,m]
    linarith only [mul_lt_mul_of_pos_right y (norm_pos_iff.mpr (centerDerivative_ne s.hit s.earlier)),
      mul_le_mul_of_nonneg_left j a.le]
  exact e (u.unique T high l (by linarith only [d,m,mul_pos a m])).symm

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
