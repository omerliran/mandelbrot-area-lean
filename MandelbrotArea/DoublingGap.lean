module

public import MandelbrotArea.LimitedSlope
public import MandelbrotArea.EqualEstimate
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
A center of exactly twice the period or a controlled multiplier derivative

If the disk contains no shorter center and at most q centers of the
same period, the absence of a doubled center gives a bound linear in q.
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

open Cluster
variable {G : ↑components} {I : Finset (↑components)} {d : ℝ}

public theorem doubled_gap (p : 0 < R) (d : Few a R n q)
    (h : critical n a = 0) (u : ∀ G : ↑components,
      period G = 2*(n+1) → (central G).val ∉ ball a R) :
    R * ‖centerDerivative a n‖ ≤ 50688*‖turn q‖ := by
  have y := mem_ball_self (x:=a) p
  obtain ⟨g,v,e⟩ := Schottky.moving d.free le_rfl ((critical_eq n a).symm.trans h) p
  have l : Limited (second n g) a R q := by
    obtain ⟨I,j,t⟩ := d.level
    refine ⟨fun _ b ↦ second_analytic v b,?_,I,j,fun _ w k ↦ t _ w ((second_hit v w).mp k)⟩
    intro z b k
    obtain ⟨G,rfl,f⟩ := second_exact d.free v b k
    exact u _ f b
  have m := l.slope p ((second_hit v y).mpr h)
  rw [← second_slope v y e h,norm_mul,Complex.norm_two]
  linarith only [m]

public theorem doubled_near (H : ↑components) (p : 0 < R)
    (h : Few (central H).val R (period H-1) q)
    (j : 50688*‖turn q‖ < R * jac H) :
    ∃ G : ↑components, period G = 2*period H ∧ (central G).val ∈ ball (central H).val R := by
  by_contra! l
  exact j.not_ge (doubled_gap p h (central_hit H).hit (by rwa [Nat.sub_add_cancel (period_pos H)]))

@[expose] public def BeforeDouble (H : ↑components) (R : ℝ) (q : ℕ) :=
  Few (central H).val R (period H-1) q ∧
    ∀ G : ↑components, period G = 2*period H → (central G).val ∉ ball (central H).val R

public theorem BeforeDouble.bound (u : BeforeDouble H R q) (p : 0 < R) :
    R * jac H ≤ 50688 * ‖winding‖ * (q+1) := by
  have k := doubled_gap p u.1 (central_hit H).hit (by
    rw [Nat.sub_add_cancel (period_pos H)]
    exact u.2)
  rw [norm_turn] at k
  unfold jac
  linarith only [k]

public theorem double_coverage (l : 0 < L) (v :
    ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ ∃ (R : ℝ) (q : ℕ),
      0 < R ∧ dist c (central H).val * (q+1) ≤ L*R ∧ BeforeDouble H R q) :
    Ample c := by
  have b := norm_pos_iff.mpr winding_ne
  apply infinite_scores (show 0 < (L*(50688*‖winding‖))^2 by positivity)
  intro t
  have k := (t.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨H,y,R,q,p,w,u⟩,j⟩ := (v.and_eventually k).exists
  have a : dist c (central H).val * jac H ≤ L*(50688*‖winding‖) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left (u.bound p) l.le,
      mul_le_mul_of_nonneg_right w (jac_pos H).le]
  exact y.not_gt (j H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) a 2))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
