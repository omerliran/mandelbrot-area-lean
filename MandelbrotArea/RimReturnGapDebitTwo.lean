module

public import MandelbrotArea.RimReturnGapDebitOne
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# An upper bound for a projection in the presence of two separated roots
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma half_two (P : Projection c S F) (h : MapsTo F (ball 0 (1/2)) S)
    (u : x ∉ S) (v : y ∉ S) (e : x ≠ y) (l : dist x c ≤ K*dist x y) :
    ‖deriv F 0‖ ≤ Chronology.price K * dist x y := by
  have a : AnalyticOnNhd ℂ (fun w ↦ F w - x) (ball (0:ℂ) (1/2)) :=
    fun _ p ↦ (P.ana _ (ball_subset_ball (by norm_num) p)).sub analyticAt_const
  have U (w) (m : w ∈ ball (0:ℂ) (1/2)) : F w - x ≠ 0 :=
    sub_ne_zero.mpr (fun d ↦ u (d ▸ h m))
  have V (w) (m : w ∈ ball (0:ℂ) (1/2)) : F w - x ≠ y - x :=
    fun d ↦ v ((show F w = y from sub_left_injective d) ▸ h m)
  rw [dist_comm x c, dist_comm x y,dist_eq_norm,dist_eq_norm] at l
  rw [dist_comm x y,dist_eq_norm]
  have H := Chronology.two a U V (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm))
    (K:=K) (by rwa [P.at_zero])
  rw [deriv_sub_const] at H
  exact H

public lemma two_disks (u : 1 ≤ L) (Y : Crowd.Many c j 2 L) (P : Projection c S F)
    (h : MapsTo F (ball 0 (1/2)) S) (w : ∀ z, (quad c)^[j] z = 0 → z ∉ S) :
    ‖deriv F 0‖ ≤ Chronology.price (L^2) * (2*L*‖critical j c‖^2) := by
  obtain ⟨r,R,p,g,D,m⟩ := Y
  have J := one_pos.trans_le u
  have U (i : Fin 2) := mem_closedBall.mp (m.inside i (mem_closedBall_self m.inner.le))
  have X := m.gap 0 1 (by decide)
  have e : D 0 ≠ D 1 := dist_pos.mp (by linarith only [X,m.inner])
  have Z : dist (D 0) c ≤ L^2 * dist (D 0) (D 1) := by
    linarith only [U 0,g,mul_le_mul_of_nonneg_left p J.le,
      mul_lt_mul_of_pos_left X (sq_pos_of_pos J),mul_pos (sq_pos_of_pos J) m.inner]
  apply (half_two P h (w _ (m.roots 0)) (w _ (m.roots 1)) e Z).trans
  apply mul_le_mul_of_nonneg_left _ (Chronology.price_pos (sq_pos_of_pos J)).le
  linarith only [U 0,U 1,g,dist_triangle_right (D 0) (D 1) c]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
