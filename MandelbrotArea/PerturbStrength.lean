module

public import MandelbrotArea.PerturbPressure
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# The quadratic coefficient along a moving orbit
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

@[expose] public def coefficient (x : ℂ) (n : ℕ) (z : ℂ) :=
  deriv (coreMap (T z) (A.trace x z) n) 0

@[expose] public def strength (x : ℂ) (n : ℕ) (z : ℂ) :=
  ‖A.post x (n+1) z‖ * ‖A.coefficient x n z‖

public theorem coefficient_analytic (h : x ∈ closure attracting) (n : ℕ) :
    AnalyticOnNhd ℂ (A.coefficient x n) (ball 0 1) := by
  intro z u
  have v := mem_ball_zero_iff.mp u
  let C := fun z ↦ coreMap (T z) (A.trace x z) n
  suffices AnalyticAt ℂ (uncurry C) (z,0) from this.deriv2.comp_of_eq
    (show AnalyticAt ℂ (fun t ↦ (t,(0:ℂ))) z from analyticAt_id.prod analyticAt_const) rfl
  let f := fun p : ℂ × ℂ ↦ (p.1,A.trace x p.1,p.2)
  let g := fun p : ℂ × ℂ ↦ (p.1,A.trace x p.1,T p.1 (A.trace x p.1,p.2))
  have t : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ A.trace x p.1) (z,0) :=
    ((A.trace_spec h).1 z u).comp_of_eq analyticAt_fst rfl
  have m : AnalyticAt ℂ f (z,0) := analyticAt_fst.prod (t.prod analyticAt_snd)
  have k := A.confined_trace v h
  have a : AnalyticAt ℂ g (z,0) := analyticAt_fst.prod (t.prod
    ((A.deformation.analytic z v.le _ (k.param.trans (by norm_num)) 0
      (by norm_num)).comp_of_eq m rfl))
  have b : Stays T n (g (z,0)) := by
    refine ⟨v.le,k.param,fun i _ ↦ ?_⟩
    simpa only [orbitAt,g,iterate_one,act,zero_pow (by decide : 2 ≠ 0)] using (k.shift 1).bound i
  exact (A.deformation.iterate b (Nat.le_succ n)).comp_of_eq a rfl

public lemma strength_continuous (h : x ∈ closure attracting) (n : ℕ) :
    ContinuousOn (A.strength x n) (ball 0 1) :=
  (A.post_analytic h (n+1)).continuousOn.norm.mul (A.coefficient_analytic h n).continuousOn.norm

public lemma coefficient_zero (h : x ∈ closure attracting) (n : ℕ) :
    A.coefficient x n 0 = deriv ((quad x)^[n]) x := by
  have m : coreMap (T 0) (A.trace x 0) n = (quad x)^[n] ∘ (fun z ↦ z+x) := by
    rw [(A.trace_spec h).2.1]
    ext z : 1
    obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    rw [core_sq,A.initial,iterate_succ_apply]
    rfl
  rw [coefficient,m]
  simpa using (((show Differentiable ℂ (quad x) by unfold quad;fun_prop).iterate
    n x).hasDerivAt.comp_of_eq (0:ℂ) ((hasDerivAt_id' (0:ℂ)).add_const x) (by simp)).deriv

public lemma inverse_orbit (l : ‖e‖ < 1) (h : x ∈ closure attracting)
    (v : 0 < R) (m : R ≤ 4) (q : ∀ j : ℕ, 0 < j → j ≤ n →
      A.post x j e ∉ ball (A.post x (n+1) e) R) :
    ∃ g, Reverse (coreMap (T e) (A.trace x e) n) g (A.post x (n+1) e) R := by
  have c := A.confined_trace l h
  obtain ⟨g,a,b,t⟩ := c.inverse_core v (add_le_add (A.post_size h (n+1) l) m |>.trans
    (by norm_num : (4:ℝ)+4 ≤ 8)) q
  exact ⟨g,v,c.core_analytic n,a,b,t⟩

end Atlas

end
end MandelbrotArea.Periods.Perturbation
