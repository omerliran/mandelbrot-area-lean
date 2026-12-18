module

public import MandelbrotArea.SurgeryFiniteSheetPeriod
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
# Bound peer count using a single nearly closest branch with few later contacts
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


public theorem count (q : ℕ) (p : 0 < δ) (t : δ ≤ 1) (b : 1 ≤ B) (k : 0 < K) :
    ∃ M : ℕ, ∀ {c H m z}, c ∉ attracting → Cloud c H m δ q → Shield c H m B →
      Earlier c m z → dist z c ≤ K*dist (critical (period H) c) c →
      (Circuit.near c (period H) ((1+δ/4)*dist c (central H).val)).card ≤ M := by
  let η := (1+δ/4)/(1+δ/2)
  have o : 0 ≤ η := by unfold η; positivity
  have j : η < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  obtain ⟨C,d,y⟩ := sign_top q (20/δ+10) b
  obtain ⟨M,h⟩ := Younger.number k (sq_pos_of_pos (one_pos.trans_le d)) o j
  refine ⟨M,?_⟩
  intro c H m z s U₀ v a f
  obtain ⟨F,u,l,i⟩ := U₀.factor s p t a
  have e := center_dist_pos s H
  let D := dist c (central H).val
  let R := (1+δ/2)*D
  have r : 0 < R := by unfold R D; positivity
  have g : 0 < dist z c := pos_of_mul_pos_right
    ((show 0 < dist (critical (period H) c) c by
      rw [dist_eq_norm,l]
      have w := Cascade.positive s (period H-1)
      rwa [Nat.sub_add_cancel (period_pos H),dist_eq_norm,l] at w).trans_le (v z a))
    (zero_le_one.trans b)
  have z₀ : dist (critical (period H) c) c = ‖F c ^ 2‖*dist z c := by
    rw [dist_eq_norm,l,norm_mul,dist_eq_norm]
  have n : ‖F c‖^2 ≤ B := by
    rw [← norm_pow]
    exact le_of_mul_le_mul_right (z₀.ge.trans (v z a)) g
  have w : 1 ≤ K*‖F c ^ 2‖ := by
    rw [z₀,← mul_assoc] at f
    exact one_le_of_le_mul_right₀ g f
  have m₀ : R < (1+δ)*D := by unfold R D; linarith only [mul_pos p e]
  apply h (f:=fun x ↦ F x ^ 2) r
    (fun _ y ↦ (u.ana _ (closedBall_subset_ball m₀ y)).pow _) _ w
  · intro G v
    obtain ⟨l,r⟩ := Circuit.mem_near.mp v
    have z := U₀.first G l (r.trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [p]) e))
    rw [i G z,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · intro G v
    rw [show η*R = (1+δ/4)*D by unfold η R; field_simp]
    exact (Circuit.mem_near.mp v).2
  intro x a
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact y u (by positivity) (by unfold R D; linarith only [mul_pos p e])
    (by unfold R D; field_simp; linarith only) (sphere_subset_closedBall a) n

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
