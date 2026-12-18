module

public import MandelbrotArea.SurgeryOneBranchEstimate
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
# An omitted branch forces a fixed lower bound on its distance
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


public theorem Stage.omitted (U₀ : Stage c H m δ) (s : c ∉ attracting)
    (p : 0 < δ) (t : δ ≤ 1) (l : i < m)
    (u : Pull c ((1+δ)*dist c (central H).val) i g)
    (w : ∀ x ∈ ball c ((1+δ)*dist c (central H).val), critical (period H) x ≠ g x) :
    ∀ x ∈ closedBall c ((1+δ/2)*dist c (central H).val),
      dist (critical (period H) x) x ≤ Younger.scale (4/δ+2)*dist (g x) x := by
  obtain ⟨F,h,e⟩ := U₀.factor s p t l u
    (show Sites c ((1+δ)*dist c (central H).val) (period H) 0 g from
      ⟨∅,le_rfl,fun _ m a ↦ (w _ m a).elim⟩)
  let d := dist c (central H).val
  have v : 0 < d := center_dist_pos s _
  have j : Punctures.Core c ((1+δ)*d) ((1+δ/2)*d) (δ*d/2) (4/δ+2) := by
    refine ⟨by positivity,by linarith only,?_⟩
    field_simp
    linarith only
  let a := (central H).val
  have n : a ∈ closedBall c ((1+δ/2)*d) := by
    rw [mem_closedBall,dist_comm]
    exact le_mul_of_one_le_left v.le (by linarith only [p])
  have r := e a (j.inside n)
  have b : critical (period H) a = a := by
    unfold a
    rw [← Nat.sub_add_cancel (period_pos H),critical_eq,iterate_succ_apply',quad,
      ← critical_eq,(central_hit H).hit,zero_pow (by decide : 2 ≠ 0),zero_add]
  rw [b,sub_self] at r
  have f := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp r.symm).resolve_right (U₀.nz l u (j.inside n)))
  have k (x) (m : x ∈ ball c ((1+δ)*d)) : F x ^ 2 ≠ 1 := by
    intro t
    have q := e x m
    rw [t,one_mul] at q
    exact w x m (sub_left_inj.mp q)
  intro x y
  have z := (Younger.sign j n y h.ana f k).1
  rw [dist_eq_norm (critical _ _),e _ (j.inside y),norm_mul,norm_pow,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) z 2) dist_nonneg

end OneBranch

end
end MandelbrotArea.Periods.Surgery
