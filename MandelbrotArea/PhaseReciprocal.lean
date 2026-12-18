module

public import MandelbrotArea.NearPhaseFloor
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
# A minimum principle for the analytic phase of a branch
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

open Cluster

open Carve.Clearance

@[expose] public def phaseMap (g : ℂ → ℂ) (n : ℕ) (x : ℂ) :=
  (x-g x)*mulAt x (g x) n ^ 2

public lemma phase_norm (g : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    ‖phaseMap g n x‖ = phaseValue x n (g x) := by
  rw [phaseMap,norm_mul,norm_pow,mul_comm,mulAt,phaseValue]

public lemma phase_ana (h : Pull a R n g) :
    AnalyticOnNhd ℂ (phaseMap g n) (ball a R) := by
  intro z m
  have d : AnalyticAt ℂ (fun v ↦ mulAt v (g v) n) z :=
    (NeutralCycle.an_weight n _).comp (analyticAt_id.prod (h.ana z m))
  exact (analyticAt_id.sub (h.ana z m)).mul (d.pow 2)

public lemma phase_ne (h : Pull a R n g) (d : clear a R n) (m : x ∈ ball a R)
    (u : g x ≠ x) : phaseMap g n x ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr u.symm) (pow_ne_zero _ (unramified
    (fun _ l e ↦ depth_lt d m l le_rfl e (h.ends _ m))))

public theorem minimum (p : 0 < r) (h : AnalyticOnNhd ℂ f (closedBall a r))
    (w : ∀ z ∈ closedBall a r, f z ≠ 0) (e : ∀ z ∈ sphere a r, 1 ≤ B*‖f z‖)
    (b : x ∈ closedBall a r) : 1 ≤ B*‖f x‖ := by
  have t (z) (m : z ∈ closedBall a r) := norm_pos_iff.mpr (w _ m)
  have a' : AnalyticOnNhd ℂ (fun z ↦ (f z)⁻¹) (closedBall a r) :=
    fun _ v ↦ (h _ v).inv (w _ v)
  rw [← inv_le_iff_one_le_mul₀ (t _ b),← norm_inv]
  rw [← closure_ball _ p.ne'] at b
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (a'.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_ b
  rw [frontier_ball _ p.ne']
  intro z u
  rw [norm_inv,inv_le_iff_one_le_mul₀ (t _ (sphere_subset_closedBall u))]
  exact e _ u

public lemma outside_boundary (H : ↑components) (m : z ∈ disk) (u : ε < ‖z‖)
    (n : ℕ) : Outside (Dirichlet.g H z) n ε := by
  intro G _ w l k
  have j : w ∈ disk := mem_ball_zero_iff.mpr ((l.trans_lt u).trans (mem_ball_zero_iff.mp m))
  have d : G = H := by
    by_contra t
    have a : Dirichlet.g H z ∈ G.val := by rw [← k,← Dirichlet.image]; exact ⟨w,j,rfl⟩
    have b : Dirichlet.g H z ∈ H.val := by rw [← Dirichlet.image]; exact ⟨z,m,rfl⟩
    exact disjoint_left.mp (components_disjoint G.property H.property
      (fun e ↦ t (Subtype.ext e))) a b
  subst G
  have b := (inverseBranch (central H)).injective j m k
  exact u.not_ge (b ▸ l)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
