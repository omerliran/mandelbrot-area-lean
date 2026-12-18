module

public import MandelbrotArea.SurgeryAngularContact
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
# A uniform lower mass in every angular cell when coverage fails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Angular

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd Energy

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}

variable {N : ℕ}


public theorem chart (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n)
    (b : D ≤ R) (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (j : 0 < N) (g : 64*N^3 * costSum c C n R D J ≤ (Layer.mass n J)^2)
    (w : ‖x‖ = 1) (h : 32*N*cellMass c n D J N x ≤ Layer.mass n J) :
    ∃ H ∈ J, dist c (central H).val * jac H ≤ C * (64 * N^3) ∧
      Distortion.Chart c H (1/(4*(C*(64*N^3)))) (16*π) := by
  have q : (0:ℝ) < 64*N^3 := by positivity
  have p := inv_pos.mpr q
  have t := (mul_inv_cancel₀ q.ne').le
  have e : costSum c C n R D J ≤ (64*N^3:ℝ)⁻¹ * (Layer.mass n J)^2 :=
    (le_inv_mul_iff₀ q).mpr g
  obtain ⟨H,k,u⟩ := contact s a m b v y j t p e w h
  rw [div_inv_eq_mul] at u
  exact ⟨H,k,u,chart_at_center s (mul_pos (one_pos.trans_le a) q) u⟩

public theorem obstruction (s : c ∉ attracting) (a : 1 ≤ C) (f : ¬Ample c) (j : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, Low c C n → ∀ D, D ≤ δ → ∀ R, D ≤ R →
      ∀ J, J ⊆ Circuit.near c n D → J.Nonempty →
        64*N^3 * costSum c C n R D J ≤ (Layer.mass n J)^2 →
        ∀ x : ℂ, ‖x‖ = 1 → Layer.mass n J < 32*N*cellMass c n D J N x := by
  obtain ⟨δ,r,h⟩ := Terminal.cost_near f s (mul_pos (one_pos.trans_le a)
    (by positivity : (0:ℝ) < 64*N^3))
  refine ⟨δ,r,fun n m D l R b J v y g x w ↦ lt_of_not_ge fun e ↦ ?_⟩
  obtain ⟨H,t,u,_⟩ := chart s a m b v y j g w e
  exact (h H (by rw [mem_closedBall,dist_comm]; exact (Circuit.mem_near.mp (v t)).2.trans l)).not_ge u

end Angular

end
end MandelbrotArea.Periods.Surgery
