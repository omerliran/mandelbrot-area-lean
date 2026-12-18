module

public import MandelbrotArea.MarkedComparison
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
# Separation from every center of the same or lower period via one analytic preimage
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

namespace Marked
open Carve

public lemma quarter (H : ↑components) (v : x ≠ (central H).val) (e : critical i x = 0) :
    1 ≤ dist x (central H).val * (4*jac H) := by
  by_contra! t
  obtain ⟨G,rfl,_⟩ := LocalSize.hit e
  have p := jac_pos H
  have y := (center_estimate H).1 (mem_ball.mpr ((lt_div_iff₀ (by positivity)).mpr t))
  exact disjoint_left.mp (components_disjoint G.property H.property
    (fun z ↦ v (by rw [show G = H from Subtype.ext z]))) (Dirichlet.center_in G) y

@[expose] public def spacingCost := Route.reach * 10^250

public lemma cost_pos : 0 < spacingCost := mul_pos Route.reach_pos (by positivity)

public theorem spacing (H : ↑components) (p : 0 < R) (k : R ≤ 2)
    (h : Pull (central H).val R (period H-1) g) (w : g (central H) = (central H).val)
    (v : x ≠ (central H).val) (l : i ≤ period H-1) (e : critical i x = 0) :
    R ≤ spacingCost * dist x (central H).val ^ 2 * jac H := by
  let D := R / Route.reach
  have a := Route.reach_pos
  have t : 0 < D := by unfold D;positivity
  have b : Route.reach*D = R := mul_div_cancel₀ _ a.ne'
  suffices m : D ≤ 10^250 * dist x (central H).val ^ 2 * jac H by
    unfold spacingCost
    linarith only [b,mul_le_mul_of_nonneg_left m a.le]
  rcases le_total (D*jac H) 2 with m|m
  · exact small_case dist_nonneg (quarter H v e) m
  obtain ⟨c,u,s⟩ := Shape.nearby m
  have r : Pull (central H).val (Route.reach*D) (period H-1) g := by rw [b];exact h
  have j := Route.based t (b.le.trans k) r (a:=(central H).val)
    (by rw [dist_self];positivity) w
  have z : Route.Site c (central H).val g (period H-1) D 1 2 := by
    refine ⟨s,t,b.le.trans k,by rw [one_mul];exact (mem_ball.mp u).le,by norm_num,r,?_⟩
    intro y o
    exact Route.from_contact j (ball_subset_ball
      (by linarith only [Route.margin t,t]) o)
  exact comparison t (jac_pos H) z w m v l e

public theorem separation (p : 0 < R) (h : Pull a R n g) (w : g a = a)
    (v : x ≠ a) (l : i ≤ n) (e : critical i x = 0) :
    R ≤ spacingCost * dist x a ^ 2 * ‖centerDerivative a n‖ := by
  have y := first_hit h (mem_ball_self p) w
  obtain ⟨H,rfl,t⟩ := Sublevel.exact_center y
  have b : 0 < n := by
    by_contra! q
    rw [show i = 0 by omega] at e
    have d := y.hit
    rw [show n = 0 by omega] at d
    exact v (e.trans d.symm)
  have k : R ≤ 2 := by
    have s : R ≤ ‖(central H).val‖ := by
      by_contra! z
      have m : (0:ℂ) ∈ ball (central H).val R := by rwa [mem_ball,dist_zero_left]
      exact h.off_value b le_rfl m (h.ends 0 m)
    exact s.trans ((Transverse.Post.of_center y.hit y.earlier).bounded 0 (Nat.zero_le _))
  simpa only [jac,t,Nat.add_sub_cancel] using spacing H p k
    (g:=g) (by rw [t,Nat.add_sub_cancel]; exact h) w v (by rw [t,Nat.add_sub_cancel]; exact l) e

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
