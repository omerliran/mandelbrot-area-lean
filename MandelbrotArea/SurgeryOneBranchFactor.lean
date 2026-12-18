module

public import MandelbrotArea.SurgeryOneBranchData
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
# The square root for the chosen branch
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


public theorem Stage.factor (U₀ : Stage c H m δ) (s : c ∉ attracting)
    (p : 0 < δ) (t : δ ≤ 1) (j : i < m)
    (h : Pull c ((1+δ)*dist c (central H).val) i g)
    (J : Sites c ((1+δ)*dist c (central H).val) (period H) q g) :
    ∃ F, Signs F c ((1+δ)*dist c (central H).val) (δ*dist c (central H).val/20) q ∧
      ∀ x ∈ ball c ((1+δ)*dist c (central H).val),
        critical (period H) x-x = F x ^ 2 * (g x-x) := by
  let R := (1+δ)*dist c (central H).val
  have d := center_dist_pos s H
  have a := h.ana.fun_sub analyticOnNhd_id
  have b (x : ℂ) (l : x ∈ ball c R) : g x - x ≠ 0 :=
    U₀.nz j h l
  obtain ⟨f,k,_,e⟩ := a.exists_root b (by decide : (2:ℕ) ≠ 0)
  have n (x : ℂ) (l : x ∈ ball c R) : f x ≠ 0 := by
    exact fun m ↦ b x l (by rw [e x l,m]; norm_num)
  let F := fun x ↦ critical (period H-1) x / f x
  have w (x : ℂ) (l : x ∈ ball c R) : critical (period H) x-x = F x ^ 2 * (g x-x) := by
    have z := Nat.sub_add_cancel (period_pos H)
    rw [← z,critical_eq,iterate_succ_apply',quad,← critical_eq,add_sub_cancel_right,e x l]
    unfold F
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (n x l))]
  have l (x : ℂ) (h : x ∈ ball c R) (a : F x ^ 2 = 1) : critical (period H) x = g x := by
    have z := w x h
    rw [a,one_mul] at z
    exact sub_left_inj.mp z
  obtain ⟨I,k₀,b₀⟩ := J
  refine ⟨F,⟨fun x m ↦ ((critical_entire _).analyticAt x).div (k x m) (n x m),
    ⟨I,k₀,fun x m t ↦ b₀ _ m (l _ m t)⟩,?_⟩,w⟩
  intro x m t₀
  have b₀ := mul_le_mul_of_nonneg_right t d.le
  have k₁ : x ∈ ball c (dist c (central H).val/2) :=
    ball_subset_ball (by linarith only [d,b₀]) m
  apply U₀.gap p j h k₁
  exact l _ (ball_subset_ball (by unfold R;linarith only [d,b₀,mul_pos p d]) m) t₀

end OneBranch

end
end MandelbrotArea.Periods.Surgery
