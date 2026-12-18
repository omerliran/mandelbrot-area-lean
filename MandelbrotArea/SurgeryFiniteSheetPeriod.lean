module

public import MandelbrotArea.SurgeryFiniteSheetFactor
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
# A derivative bound from finitely many later contacts per moving branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


@[expose] public def Shield (c : ℂ) (H : ↑components) (m : ℕ) (B : ℝ) :=
  ∀ z, Earlier c m z → dist (critical (period H) c) c ≤ B*dist z c

public theorem period_bound (q : ℕ) (p : 0 < δ) (t : δ ≤ 1) (a : 0 < A) (b : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c H m}, c ∉ attracting → Cloud c H m δ q → Shield c H m B →
      Low c A (period H+m) → ‖dyn c (period H)‖ ≤ C := by
  obtain ⟨K,k,h⟩ := sign_bottom q (20/δ)
  let η := 1/(B*K)
  have l := one_pos.trans_le k
  have o := one_pos.trans_le b
  have e : 0 < η := by unfold η; positivity
  have g : η ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le b k)
  refine ⟨4096*A*(B*10^126)/η^2,by positivity,?_⟩
  intro c H m s U₀ v w
  have y := Cascade.positive s (period H-1)
  rw [Nat.sub_add_cancel (period_pos H)] at y
  apply Cascade.derivative s a e g b y v _ w
  refine ⟨by rw [one_mul],?_⟩
  intro z j
  obtain ⟨F,u,r,d⟩ := U₀.factor s p t j
  have f := center_dist_pos s H
  have m₀ : (central H).val ∈ closedBall c (dist c (central H).val) := by
    rw [mem_closedBall,dist_comm]
  have j₀ := h u (by positivity) (by linarith only [mul_pos p f])
    (by field_simp; exact le_rfl) m₀ (d H rfl)
  have r₀ : critical (period H) c-z = (F c ^ 2 - 1) * (z-c) := by
    rw [sub_mul,one_mul,← r]
    ring
  have u₀ : dist z c ≤ K * dist (critical (period H) c) z := by
    rw [dist_eq_norm,dist_eq_norm,r₀,norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) j₀
  rw [show η = 1/(B*K) from rfl,one_div,inv_mul_le_iff₀ (by positivity),mul_assoc]
  exact (v z j).trans (mul_le_mul_of_nonneg_left u₀ o.le)

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
