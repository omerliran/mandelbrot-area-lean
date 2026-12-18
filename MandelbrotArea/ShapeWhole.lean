module

public import MandelbrotArea.ShapeDomain
public import MandelbrotArea.PeriodCosts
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
A bounded-return region cannot cut a component of the interior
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

public lemma sample_bound (H : ↑components) (h : x ∈ M) (k : ℕ) :
    ‖sample H k x‖ ≤ 4^(period H-1)*2 := by
  have b (j : ℕ) : ‖(quad x)^[j] 0‖ ≤ 2 := by
    cases j with
    | zero => norm_num
    | succ j => rw [zero_start]; exact critical_bound h j
  rw [sample,phase,norm_mul]
  exact mul_le_mul (Dirichlet.estimates h _).1 (b _) (norm_nonneg _) (by positivity)

public lemma stable (m : Step H 4 (1/4)) (a : x ∈ interior M) (b : x ∈ boundedReturns H) :
    x ∈ interior (boundedReturns H) := by
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  obtain ⟨t,h⟩ := inside_bound m b
  have g := (project_deriv H x).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖project H x‖ < 4 by linarith only [t]))
  let L : ℝ := 4^(period H-1)*2+3
  have d : 0 < L/r := by unfold L; positivity
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [g,ball_mem_nhds x p,ball_mem_nhds x (inv_pos.mpr d)] with y w v j
  refine ⟨le_of_lt w,fun k ↦ ?_⟩
  have S : MapsTo (sample H k) (ball x r) (closedBall (sample H k x) L) := by
    intro z q
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (sample_bound H (u q) k) (h k))
  have T := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z _ ↦ (sample_analytic H k z).differentiableAt.differentiableWithinAt) S v
  have e : dist (sample H k y) (sample H k x) ≤ 1 :=
    T.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp j).le d.le).trans
      (mul_inv_cancel₀ d.ne').le)
  rw [dist_eq_norm] at e
  linarith only [e,h k,norm_sub_norm_le (sample H k y) (sample H k x)]

public theorem whole {U : Set ℂ} (m : Step H 4 (1/4))
    (c : IsPreconnected U) (d : U ⊆ interior M) (t : x ∈ U) (b : x ∈ boundedReturns H) :
    U ⊆ boundedReturns H := by
  have h : U ⊆ interior (boundedReturns H) ∪ (boundedReturns H)ᶜ := by
    intro z w
    by_cases r : z ∈ boundedReturns H
    · exact .inl (stable m (d w) r)
    exact .inr r
  exact (c.subset_left_of_subset_union isOpen_interior (boundedReturns_closed H).isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) h ⟨x,t,stable m (d t) b⟩).trans
    interior_subset

public theorem whole_component (m : Step H 4 (1/4)) (t : x ∈ G.val)
    (b : x ∈ boundedReturns H) : G.val ⊆ boundedReturns H := by
  have h : IsPreconnected G.val := by
    obtain ⟨_,_,e⟩ := G.property
    rw [← e]
    exact isPreconnected_connectedComponentIn
  exact whole m h (interior_maximal (component_sub G) (component_open G.property)) t b

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
