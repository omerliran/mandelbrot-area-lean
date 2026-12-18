module

public import MandelbrotArea.SurgeryThresholdDisk
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniform lower bounds throughout any fixed inner fraction at thick parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Threshold

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public theorem thick (u : ThickAt S c) (o : ∀ y ∈ S, y ∉ attracting) (p : σ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} {n : ℕ}, 0 < R → R ≤ δ →
      Schottky.clear c R n → ∀ {x : ℂ}, dist c x ≤ σ * R → ¬Located x n := by
  let b := (1-σ)/10^12
  have l : 0 < b := div_pos (sub_pos.mpr p) (by norm_num)
  obtain ⟨K,a⟩ := exists_nat_gt (1/b)
  rw [div_lt_iff₀ l] at a
  obtain ⟨d,q,h⟩ := u K
  refine ⟨d/b,div_pos q l,?_⟩
  intro R n r k w x v m
  rw [le_div_iff₀ l] at k
  have t : dist c x ≤ (K:ℝ)*(R*b) := by
    linarith only [v,mul_le_mul_of_nonneg_right p.le r.le,mul_le_mul_of_nonneg_right a.le r.le]
  obtain ⟨y,e,g⟩ := h (R*b) (mul_pos r l) k x t
  rw [dist_comm] at g
  have j := m.separation le_rfl w (o y e)
  unfold b at g
  linarith only [j,v,g,mul_lt_mul_of_pos_right p r]

public lemma Located.mono (v : Located x i) (h : i ≤ n) : Located x n := by
  intro y u
  obtain ⟨H,t,q⟩ := v y u
  exact ⟨H,t.trans h,q⟩

public theorem lower (u : ThickAt S c) (o : ∀ y ∈ S, y ∉ attracting) (p : σ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} {n : ℕ}, 0 < R → R ≤ δ →
      Schottky.clear c R n → ∀ {x : ℂ}, dist c x ≤ σ * R →
      ∀ i ≤ n, 1 ≤ fee i * ‖dyn x i‖ ∧ (914*i ≤ n → ¬DeepPoint x i) := by
  obtain ⟨δ,q,h⟩ := thick u o p
  refine ⟨δ,q,?_⟩
  intro R n r k w x v i j
  have b := h r k w v
  exact ⟨le_of_not_gt (fun z ↦ b ((locate z).mono j)),fun a z ↦ b ((deep z).mono a)⟩

public theorem lower_ae (p : σ < 1) :
    ∀ᵐ c ∂volume.restrict exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} {n : ℕ}, 0 < R → R ≤ δ →
      Schottky.clear c R n → ∀ {x : ℂ}, dist c x ≤ σ * R →
      ∀ i ≤ n, 1 ≤ fee i * ‖dyn x i‖ ∧ (914*i ≤ n → ¬DeepPoint x i) := by
  filter_upwards [thick_ae exceptional] with c h using lower h (fun _ y ↦ y.2) p

end Threshold

end
end MandelbrotArea.Periods.Surgery
