module

public import MandelbrotArea.PerturbTrace
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bounded analytic motion of every finite postcritical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

public lemma confined_label (l : ‖e‖ < 1) (i : Label) :
    Confined (T e) (A.loc i e) 0 :=
  ((A.label i.1).inside l (mem_ball_zero_iff.mp i.2.property)).capture.1

public lemma confined_target (l : ‖e‖ < 1) (h : y ∈ closure (A.target e)) :
    Confined (T e) y 0 := by
  have m (k : ℕ) : Stays T k (e,y,0) := by
    refine closure_minimal (t:={z | Stays T k (e,z,0)}) ?_
      ((A.deformation.closed k).preimage
        (show Continuous (fun z : ℂ ↦ (e,z,(0:ℂ))) by fun_prop)) h
    rw [target,← A.loc_range]
    rintro _ ⟨i,rfl⟩
    have u := A.confined_label l i
    exact ⟨l.le,u.param,fun j _ ↦ u.bound j⟩
  exact ⟨A.deformation.small e l.le,(m 0).param,fun j ↦ (m j).iter j le_rfl⟩

public lemma confined_graph (l : ‖e‖ < 1) (h : (x,y) ∈ A.graph e) :
    Confined (T e) y 0 := by
  apply A.confined_target l
  rw [← A.target_eq l]
  exact ⟨_,h,rfl⟩

public lemma confined_trace (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    Confined (T e) (A.trace x e) 0 :=
  A.confined_graph l ((A.trace_spec h).2.2 e l)

@[expose] public def post (x : ℂ) (i : ℕ) (e : ℂ) :=
  track (T e) (A.trace x e) i

public lemma post_start (h : x ∈ closure attracting) (i : ℕ) :
    A.post x i 0 = (quad x)^[i] 0 := by
  rw [post,track,(A.trace_spec h).2.1,A.initial]

public lemma post_size (h : x ∈ closure attracting) (i : ℕ) (l : ‖e‖ < 1) :
    ‖A.post x i e‖ ≤ 4 :=
  ((A.confined_trace l h).shift i).tight.le

public lemma post_analytic (h : x ∈ closure attracting) (i : ℕ) :
    AnalyticOnNhd ℂ (A.post x i) (ball 0 1) := by
  intro z t
  have l := mem_ball_zero_iff.mp t
  have c := A.confined_trace l h
  have v : Stays T i (z,A.trace x z,0) :=
    ⟨l.le,c.param,fun j _ ↦ c.bound j⟩
  exact (A.deformation.iterate v (Nat.le_succ i)).comp_of_eq
    (show AnalyticAt ℂ (fun e ↦ (e,A.trace x e,(0:ℂ))) z from
      analyticAt_id.prod (((A.trace_spec h).1 z t).prod analyticAt_const)) rfl

public lemma post_zero (x e : ℂ) : A.post x 0 e = 0 := rfl

public lemma post_label (l : ‖e‖ < 1) (i : Label) (j : ℕ) :
    A.post (A.loc i 0) j e = track (T e) (A.loc i e) j := by
  rw [post,A.trace_label l i]

public lemma label_source (i : Label) : A.loc i 0 ∈ closure attracting := by
  rw [← A.starts]
  exact subset_closure ⟨i,rfl⟩

end Atlas

end
end MandelbrotArea.Periods.Perturbation
