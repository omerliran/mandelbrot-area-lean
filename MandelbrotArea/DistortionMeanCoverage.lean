module

public import MandelbrotArea.DistortionRecover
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
# A coverage condition from the upper comparison of two circle means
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

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility

open MeasureTheory MeromorphicOn Real

variable {N k : ℕ}


/-- Only a comparison of geometric means is needed. The restriction on
depth is numerical and no clearance is required. -/
public theorem recovered_bound (H : ↑components) (p : 0 < R)
    (w : m < period H) (q : m*(2^(m+1)-2) ≤ period H) (d : 0 < B)
    (e : capMean (central H) R (period H+m) ≤
      B * spatial (central H) m (probe (central H) (period H-1) B)) :
    R*Periods.jac H ≤ B := by
  by_contra! h
  have u := (unrestricted H p w q).trans e
  have v := probe_pos (central_hit H) d
  apply (mul_lt_mul_of_pos_right h (spatial_pos (central H).val m v)).not_ge
  refine le_trans (mul_le_mul_of_nonneg_left (spatial_mono _ _ ?_) (mul_pos p (jac_pos H)).le) u
  exact div_le_div_of_nonneg_right h.le (by positivity)

@[expose] public def Balanced (c : ℂ) (H : ↑components) (K B : ℝ) : Prop :=
  let a := (central H).val
  let p := period H
  ∃ R m, 0 < R ∧ dist c a ≤ K*R ∧ m < p ∧ m*(2^(m+1)-2) ≤ p ∧
    capMean a R (p+m) ≤ B * spatial a m (probe a (p-1) B)

public theorem Balanced.score (s : Balanced c H K B) (q : 0 ≤ K) (b : 0 < B) :
    dist c (central H).val * Periods.jac H ≤ K*B := by
  obtain ⟨R,m,p,l,d,j,r⟩ := s
  refine (mul_le_mul_of_nonneg_right l (jac_pos H).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (recovered_bound H p d j b r) q

public theorem mean_coverage (q : 0 < K) (b : 0 < B)
    (t : {H | Balanced c H K B}.Infinite) : Ample c := by
  refine infinite_scores (B:=(K*B)^2) (by positivity) (t.mono ?_)
  intro H e
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le)
    (Balanced.score e q.le b) _

public theorem mean_sequence (q : 0 < K) (b : 0 < B)
    (V : ℕ → ↑components) (i : Injective V)
    (t : ∀ j : ℕ, Balanced c (V j) (K*√((j:ℝ)+1)) B) : Ample c := by
  refine ample_of_scores V i (K:=(K*B)^2) (by positivity) ?_
  intro j
  refine (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos (V j)).le)
    ((t j).score (by positivity) b) 2).trans ?_
  rw [mul_right_comm K _ B,mul_pow,Real.sq_sqrt (by positivity)]

public theorem forced_excess (h : ¬Ample c) (q : 0 < K) (b : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ H : ↑components, j ≤ period H →
      let a := (central H).val
      let p := period H
      ∀ R m, 0 < R → dist c a ≤ K*R → m < p → m*(2^(m+1)-2) ≤ p →
      B * spatial a m (probe a (p-1) B) < capMean a R (p+m) := by
  have d : Set.Finite {H | Balanced c H K B} :=
    not_infinite.mp (fun t ↦ h (mean_coverage q b t))
  have g := (d.eventually_all (p:=fun H j ↦ period H < j)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  filter_upwards [g] with j s H l
  dsimp only
  intro R m p w k u
  exact lt_of_not_ge (fun t ↦ (s H ⟨R,m,p,w,k,u,t⟩).not_ge l)

end
end MandelbrotArea.Periods.Distortion
