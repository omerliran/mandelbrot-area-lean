module

public import MandelbrotArea.PerturbStrength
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
# Transporting derivative bounds by an excluded interval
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

public structure Gap (A : Atlas T) (x : ℂ) (n : ℕ) (e : ℂ) (K : ℝ) : Prop where
  lower : 1 ≤ K
  first : 0 < n
  pos : 0 < ‖A.post x (n+1) e‖
  earlier : ∀ i : ℕ, 0 < i → i ≤ n → 64*K*‖A.post x (n+1) e‖ < ‖A.post x i e‖
  twice : ‖A.post x ((n+1)*2) e‖ ≤ K*‖A.post x (n+1) e‖

public lemma Gap.invert {A : Atlas T} (m : Gap A x n e K)
    (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    ∃ g, Reverse (coreMap (T e) (A.trace x e) n) g (A.post x (n+1) e)
      (32*K*‖A.post x (n+1) e‖) := by
  have y := m.lower
  have p := m.pos
  have v : ‖A.post x (n+1) e‖ ≤ K*‖A.post x (n+1) e‖ := le_mul_of_one_le_left p.le y
  apply A.inverse_orbit l h (by positivity)
  · linarith only [p,v,m.earlier 1 Nat.one_pos m.first,A.post_size h 1 l]
  intro j t b w
  have r := dist_triangle (A.post x j e) (A.post x (n+1) e) 0
  rw [dist_zero_right,dist_zero_right] at r
  linarith only [v,p,r,m.earlier j t b,mem_ball.mp w]

public lemma Gap.small {A : Atlas T} (m : Gap A x n e K)
    (l : ‖e‖ < 1) (h : x ∈ closure attracting)
    (q : A.strength x n e ≤ 6*K) : A.strength x n e ≤ 4*K := by
  obtain ⟨g,a⟩ := m.invert l h
  have p := m.pos
  have b := m.lower
  have v : ‖A.post x (n+1) e‖ ≤ K*‖A.post x (n+1) e‖ := le_mul_of_one_le_left p.le b
  have t : dist (coreMap (T e) (A.trace x e) n (A.post x (n+1) e ^ 2)) (A.post x (n+1) e)
      ≤ (2*K)*‖A.post x (n+1) e‖ := by
    change dist (coreMap (T e) (A.trace x e) n (track (T e) (A.trace x e) (n+1) ^ 2)) _ ≤ _
    rw [core_twice,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      change ‖A.post x ((n+1)*2) e‖ + _ ≤ _
      linarith only [v,m.twice])
  have u : 4*‖A.post x (n+1) e‖ * ‖deriv (coreMap (T e) (A.trace x e) n) 0‖ *
      ‖A.post x (n+1) e‖ < 32*K*‖A.post x (n+1) e‖ := by
    apply mul_lt_mul_of_pos_right _ p
    unfold strength coefficient at q
    linarith only [q,b]
  exact (a.pressure p u (by linarith only [t,v,p]) t).trans (by linarith)

public theorem barrier (h : x ∈ closure attracting) (l : r < 1) (v : ‖e‖ ≤ r)
    (u : ∀ z : ℂ, ‖z‖ ≤ r → A.Gap x n z K)
    (t : A.strength x n 0 ≤ 6*K) : A.strength x n e ≤ 4*K := by
  have d := (norm_nonneg e).trans v
  have y := mem_closedBall_zero_iff.mpr v
  have z := mem_closedBall_self (x:=(0:ℂ)) d
  have w := (u e v).lower
  suffices A.strength x n e ≤ 6*K from (u e v).small (v.trans_lt l) h this
  by_contra! p
  obtain ⟨a,b,q⟩ := (convex_closedBall (0:ℂ) r).isPreconnected.intermediate_value z y
    ((A.strength_continuous h n).mono (closedBall_subset_ball l))
    (show 6*K ∈ Icc (A.strength x n 0) (A.strength x n e) from ⟨t,p.le⟩)
  have s := mem_closedBall_zero_iff.mp b
  linarith only [(u a s).small (s.trans_lt l) h q.le,q,w]

end Atlas

end
end MandelbrotArea.Periods.Perturbation
