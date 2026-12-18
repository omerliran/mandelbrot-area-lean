module

public import MandelbrotArea.PreimageSeparation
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
Omitted target sizes control injectivity up to the last step of the iterate.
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
variable (found : Nearest a n r)
include found

public lemma extend_moduli (k : i < n) (t : x ∈ ball a r)
    (v : ∀ j, j+1 < n → ‖(quad a)^[j] x‖ ≤ 3 * ‖critical j a‖) :
    ‖(quad a)^[i] x‖ ≤ 32 * ‖(quad a)^[i] a‖ := by
  rw [← critical_eq]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt k) with b|b
  · linarith only [v _ b,norm_nonneg (critical i a)]
  cases i with
  | zero =>
    have d := mem_ball.mp t
    have q : r ≤ ‖a‖ := by simpa using found.minimum 0 ⟨0,k,rfl⟩
    change ‖x‖ ≤ 32*‖a‖
    rw [dist_eq_norm] at d
    linarith only [d,q,norm_nonneg a,norm_sub_norm_le x a]
  | succ j =>
    have u := v _ (by omega : j+1 < n)
    have m : ‖critical (j+1) a‖ ≤ 2 :=
      (Transverse.Post.of_center found.first.hit found.first.earlier).bounded _ k.le
    have f : ‖a‖ = ‖critical (j+1) a‖^2 := by
      have e := found.first.hit
      rw [← b,critical] at e
      have q := congrArg norm (eq_neg_of_add_eq_zero_left e)
      rwa [norm_pow,norm_neg,eq_comm] at q
    have q := norm_sub_le (critical (j+1) a) a
    rw [critical,add_sub_cancel_right,norm_pow] at q
    change ‖critical j a‖^2 ≤ ‖critical (j+1) a‖ + ‖a‖ at q
    rw [iterate_succ_apply',quad]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    have j₁ : ‖a‖ ≤ 2*‖critical (j+1) a‖ := by
      rw [f]
      nlinarith only [m,norm_nonneg (critical (j+1) a)]
    linarith only [q,j₁,pow_le_pow_left₀ (norm_nonneg _) u 2,norm_nonneg (critical (j+1) a)]

public lemma moduli (l : 0 ≤ L) (v : Targets a n L) (k : i < n)
    (t : x ∈ ball a (safe r/(L+12))) :
    ‖(quad a)^[i] x‖ ≤ 32 * ‖(quad a)^[i] a‖ :=
  found.extend_moduli k (safe_sub found.positive (ball_subset_ball
    (div_le_self (safe_pos found.positive).le (by linarith : 1 ≤ L+12)) t))
    (fun _ b ↦ found.target_bound l v b t)

public theorem injective (l : 0 ≤ L) (v : Targets a n L) :
    InjOn ((quad a)^[n]) (ball a (safe r/(L+12)/(4*32))) := by
  have p := safe_pos found.positive
  apply inject_of_moduli (by positivity) (by norm_num)
  · intro i k
    rw [← critical_eq]
    exact found.first.earlier _ k
  exact fun _ k _ ↦ found.moduli l v k

public theorem spaced (l : 0 ≤ L) (v : Targets a n L) : Spaced a n (10^11*(L+12)) := by
  intro z b e
  obtain ⟨y,w,d⟩ := found.attains
  refine ⟨y,w,?_⟩
  rw [d]
  have p : 0 < safe r/(L+12)/(4*32) := by have t := safe_pos found.positive; positivity
  have q : safe r/(L+12)/(4*32) ≤ dist z a := by
    by_contra! t
    exact e (found.injective l v (mem_ball.mpr t) (mem_ball_self p)
      (b.trans (found.first.hit.symm.trans (critical_eq _ _))))
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by linarith : 0 < L+12),safe] at q
  linarith only [q,dist_nonneg (x:=z) (y:=a),mul_nonneg l (dist_nonneg (x:=z) (y:=a))]
end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
