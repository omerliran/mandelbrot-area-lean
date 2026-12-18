module

public import MandelbrotArea.SurgeryOneBranchAnnulus
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A bounded holomorphic function with value one away from the center stays uniformly nonzero there
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem central_floor (p : 0 < δ) (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a d f}, 0 < d → dist a c = d →
      AnalyticOnNhd ℂ f (closedBall c ((1+δ)*d)) →
      (∀ z ∈ sphere c ((1+δ)*d), ‖f z‖ ≤ B) →
      Omits f c (d/2) → f a = 1 → 1 ≤ K*‖f c‖ := by
  obtain ⟨n,t⟩ := pow_unbounded_of_one_lt (2*B) (show 1 < 1+δ by linarith only [p])
  have h : 1 ≤ 2*(4:ℝ)^n := by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=n)]
  refine ⟨Punctures.cost 2 (2*4^n),Punctures.cost_one h _,?_⟩
  intro c a d f u l v w e g
  have m : Punctures.Core c (d/2) (d/4) (d/4) 2 :=
    ⟨by positivity,by linarith only,by linarith only⟩
  by_contra! j
  have k := annulus (B:=1/(2*d^n)) (by positivity : 0 < d/4) (by linarith only [u])
    (lt_mul_of_one_lt_left u (by linarith only [p])) l v n
  have y (x) (b : x ∈ sphere c (d/4)) :
      ‖f x‖ ≤ 1/(2*d^n)*(d/4)^n := by
    have o : 0 < ‖f x‖ := norm_pos_iff.mpr (e.nz _ (m.inside (sphere_subset_closedBall b)))
    have q : 2*4^n < ‖(f x)⁻¹‖ := by
      by_contra! r
      have z := m.apply (sphere_subset_closedBall b) (mem_closedBall_self (by positivity : 0 ≤ d/4))
        e.inv h r
      rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (e.nz _ (mem_ball_self (half_pos u))))] at z
      exact j.not_ge z
    rw [norm_inv,← one_div,lt_div_iff₀ o] at q
    rw [div_pow]
    field_simp
    linarith only [q]
  have b (z) (x : z ∈ sphere c ((1+δ)*d)) :
      ‖f z‖ ≤ 1/(2*d^n)*((1+δ)*d)^n := by
    apply (w z x).trans
    rw [mul_pow]
    field_simp
    linarith only [t]
  have z := k y b
  rw [g,norm_one] at z
  field_simp at z
  norm_num at z

end OneBranch

end
end MandelbrotArea.Periods.Surgery
