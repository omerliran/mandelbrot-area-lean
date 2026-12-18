module

public import MandelbrotArea.ClusterWeights
public import MandelbrotArea.PointwiseSplit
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
# A closest center at a finite cutoff cannot persist

The open ball from an exterior point out to a center meets the
attracting locus. By connectedness it meets its frontier, which
contains accumulation points of centers.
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

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


public theorem closer (s : c ∉ attracting) (H : ↑components) :
    ∃ G : ↑components, dist c (central G).val < dist c (central H).val := by
  let d := dist c (central H).val
  have p : 0 < d := center_dist_pos s H
  have h : (central H).val ∈ closure (ball c d) := by
    rw [closure_ball _ p.ne',mem_closedBall,dist_comm]
  have v := mem_closure_iff.mp h _ attracting_open
    (show (central H).val ∈ attracting by
      rw [← components_cover]
      exact mem_iUnion.mpr ⟨H,Dirichlet.center_in H⟩)
  have k : (ball c d ∩ frontier attracting).Nonempty := by
    by_contra t
    have j (x : ℂ) (a : x ∈ ball c d) : x ∈ attracting ∪ (closure attracting)ᶜ := by
      by_cases w : x ∈ attracting
      · exact Or.inl w
      exact Or.inr fun z ↦ t ⟨x,a,z,fun y ↦ w (interior_subset y)⟩
    have l := j c (mem_ball_self p)
    obtain ⟨x,_,a,b⟩ := (convex_ball c d).isPreconnected _ _ attracting_open
      isClosed_closure.isOpen_compl (fun x ↦ j x) (by rwa [inter_comm]) ⟨c,mem_ball_self p,l.resolve_left s⟩
    exact b (subset_closure a)
  rw [ReturnRatio.frontier_eq] at k
  obtain ⟨x,y,z⟩ := k
  obtain ⟨w,e,b⟩ := mem_closure_iff.mp (boundary_centers z) _ isOpen_ball y
  let G := componentOf ⟨w,b⟩
  have r : central G = ⟨w,b⟩ := center_bijection.1 (central_spec G)
  refine ⟨G,?_⟩
  rw [r,dist_comm]
  exact mem_ball.mp e

@[expose] public def Nearest (c : ℂ) (n : ℕ) (H : ↑components) :=
  period H ≤ n ∧ ∀ G : ↑components, period G ≤ n → dist c (central H).val ≤ dist c (central G).val

public lemma Fit.nearest (v : Fit c C n H I L k) (s : c ∉ attracting) : Nearest c n H := by
  refine ⟨v.period_le,fun G b ↦ ?_⟩
  by_cases a : G ∈ I
  · exact v.outer G a
  have l := v.large
  have p := center_dist_pos s H
  have w : 1 ≤ 16 * ((period H/period G+1:ℕ):ℝ)^2 := by
    push_cast
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))
  apply le_trans _ (v.contains G a b)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left p.le (one_le_mul_of_one_le_of_one_le w (by linarith))

public lemma no_fixed (s : c ∉ attracting) (H : ↑components) :
    ∀ᶠ n : ℕ in atTop, ¬Nearest c n H := by
  obtain ⟨G,w⟩ := closer s H
  filter_upwards [eventually_ge_atTop (period G)] with n a h using w.not_ge (h.2 G a)

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
