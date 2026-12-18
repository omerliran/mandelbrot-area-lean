module

public import MandelbrotArea.SurgeryOneBranchCoverage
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
# One precritical branch whose distance is comparable to the critical return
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


@[expose] public def Comparable (c : ℂ) (H : ↑components) (m : ℕ) (δ K : ℝ) (q : ℕ) :=
  ∃ i < m, ∃ g, Pull c ((1+δ)*dist c (central H).val) i g ∧
    dist (g c) c ≤ K*dist (critical (period H) c) c ∧
    dist (critical (period H) c) c ≤ K*dist (g c) c ∧
    Sites c ((1+δ)*dist c (central H).val) (period H) q g

@[expose] public def Bound (c : ℂ) (H : ↑components) (m : ℕ) (δ K C : ℝ) :=
  ∃ i < m, ∃ g, Pull c ((1+δ)*dist c (central H).val) i g ∧
    dist (g c) c ≤ K*dist (critical (period H) c) c ∧
    ∀ x ∈ closedBall c ((1+δ/2)*dist c (central H).val),
      dist (critical (period H) x) x ≤ C*dist (g x) x

public theorem bounded (q : ℕ) (p : 0 < δ) (t : δ ≤ 1) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c H m}, c ∉ attracting → Stage c H m δ →
      Comparable c H m δ K q → Bound c H m δ K C := by
  obtain ⟨T,o,y⟩ := sign_top q (20/δ+10) k
  refine ⟨T^2,one_le_pow₀ o,?_⟩
  rintro c H m s U₀ ⟨i,a,g,h,e,v,n⟩
  refine ⟨i,a,g,h,e,?_⟩
  intro x l
  have d := center_dist_pos s H
  have u : (1+δ/2)*dist c (central H).val < (1+δ)*dist c (central H).val :=
    mul_lt_mul_of_pos_right (by linarith only [p]) d
  have r := mem_ball_self (x:=c) (by positivity : 0 < (1+δ)*dist c (central H).val)
  obtain ⟨F,h₀,f₀⟩ := U₀.factor s p t a h n
  have A : ‖F c‖^2 ≤ K := by
    rw [dist_eq_norm,f₀ _ r,norm_mul,norm_pow,dist_eq_norm] at v
    exact le_of_mul_le_mul_right v (norm_pos_iff.mpr (U₀.nz a h r))
  have X := y h₀ (by positivity) (by linarith only [mul_pos p d])
    (by field_simp; linarith only) l A
  rw [dist_eq_norm (critical _ _),f₀ _ (closedBall_subset_ball u l),norm_mul,norm_pow,
    ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) X _) dist_nonneg

end OneBranch

end
end MandelbrotArea.Periods.Surgery
