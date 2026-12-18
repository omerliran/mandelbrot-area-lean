module

public import MandelbrotArea.DistortionOmission
public import MandelbrotArea.CenterClearance
public import MandelbrotArea.CubicVacancy
public import MandelbrotArea.MovingZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Moving omitted values as a test for center coverage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}


/-- The test only counts the zeros of the return polynomial in the source
disk. There is no hypothesis on lower periods which do not divide n+1. -/
public structure Avoids (n : ℕ) (a : ℂ) (R : ℝ) (F G : ℂ → ℂ) (E : Finset ℂ) : Prop where
  pos : 0 < R
  parameters : AnalyticOnNhd ℂ F (ball a R)
  target : AnalyticOnNhd ℂ G (ball a R)
  nz : ∀ t ∈ ball a R, G t ≠ 0
  miss : ∀ t ∈ ball a R, critical n (F t) ≠ G t
  covered : ∀ t ∈ ball a R, critical n (F t) = 0 → t ∈ E

public theorem Avoids.bound (s : Avoids n a R F G E) (v : critical n (F a) = 0) :
    R*‖deriv F a‖*‖centerDerivative (F a) n‖ ≤
    25344*π*E.card*(‖dyn (F a) n‖*‖G a‖) := by
  have b : AnalyticOnNhd ℂ (critical n ∘ F) (ball a R) :=
    fun x t ↦ ((critical_entire n).analyticAt (F x)).comp (s.parameters _ t)
  have h := moving b s.pos v s.target s.nz s.miss _ s.covered
  rw [deriv_comp a (critical_entire n _) (s.parameters _ (mem_ball_self s.pos)).differentiableAt,
    norm_mul] at h
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (dyn (F a) n))]

/-- No injectivity of the parameter disk or the target is assumed. -/
public theorem Avoids.center (s : Avoids (period H-1) a R F G E)
    (t : F a = (central H).val) :
    R*‖deriv F a‖*Periods.jac H ≤
    25344*π*E.card*(‖dyn (F a) (period H-1)‖*‖G a‖) := by
  have v : critical (period H-1) (F a) = 0 := by rw [t]; exact (central_hit H).hit
  have q := s.bound v
  rw [t] at q ⊢
  exact q

/-- The ambient test radius is allowed to be smaller than the distance
to the parameter by a fixed factor. -/
public theorem Avoids.score_bound (s : Avoids (period H-1) a R F G E)
    (t : F a = (central H).val) (q : 0 ≤ K) (d : dist c (F a) ≤ K*(R*‖deriv F a‖)) :
    dist c (central H).val * Periods.jac H ≤
    K * (25344*π*E.card*(‖dyn (F a) (period H-1)‖*‖G a‖)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.center t) q)
  rw [← mul_assoc,← t]
  exact mul_le_mul_of_nonneg_right d (jac_pos _).le

/-- A certificate expressed with one moving value of the return polynomial.
The product includes the actual number of distinct zeros that are counted,
the target size and the dynamical derivative. -/
@[expose] public def MovingTest (c : ℂ) (H : ↑components) (K B : ℝ) : Prop :=
  ∃ a R F G E, Avoids (period H-1) a R F G E ∧ F a = (central H).val ∧
    dist c (F a) ≤ K*(R*‖deriv F a‖) ∧
    (E.card:ℝ)*(‖dyn (F a) (period H-1)‖*‖G a‖) ≤ B

public theorem MovingTest.score (s : MovingTest c H K B) (q : 0 ≤ K) :
    dist c (central H).val * Periods.jac H ≤ K * (25344*π*B) := by
  obtain ⟨a,R,F,G,E,u,t,g,v⟩ := s
  refine (u.score_bound t q g).trans (mul_le_mul_of_nonneg_left ?_ q)
  rw [mul_assoc (25344*π)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

public theorem moving_coverage (q : 0 < K) (b : 0 < B)
    (t : {H | MovingTest c H K B}.Infinite) : Ample c := by
  refine infinite_scores (B:=(K*(25344*π*B))^2) (by positivity) (t.mono ?_)
  intro H e
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
    (MovingTest.score e q.le) _

public theorem moving_sequence (q : 0 < K) (b : 0 < B)
    (V : ℕ → ↑components) (i : Injective V)
    (t : ∀ j : ℕ, MovingTest c (V j) K (B*√((j:ℝ)+1))) : Ample c := by
  refine ample_of_scores V i (K:=(K*(25344*π*B))^2) (by positivity) ?_
  intro j
  refine (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos (V j)).le)
    ((t j).score q.le) 2).trans ?_
  rw [← mul_assoc (25344*π),← mul_assoc K,mul_pow,Real.sq_sqrt (by positivity)]

/-- Failure forces every such disk for every sufficiently late center
to have large target size or many zeros, regardless of how it was chosen. -/
public theorem many_zeros (h : ¬Ample c) (q : 0 < K) (b : 0 < B) :
    ∀ᶠ m : ℕ in atTop, ∀ H : ↑components, m ≤ period H →
      ∀ a R F G E, Avoids (period H-1) a R F G E → F a = (central H).val →
        dist c (F a) ≤ K*(R*‖deriv F a‖) →
        B < (E.card:ℝ)*(‖dyn (F a) (period H-1)‖*‖G a‖) := by
  have d : Set.Finite {H | MovingTest c H K B} :=
    not_infinite.mp (fun t ↦ h (moving_coverage q b t))
  have g := (d.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  filter_upwards [g] with m s H l a R F G E y u v
  exact lt_of_not_ge (fun e ↦ (s H ⟨a,R,F,G,E,y,u,v,e⟩).not_ge l)

end
end MandelbrotArea.Periods.Distortion
