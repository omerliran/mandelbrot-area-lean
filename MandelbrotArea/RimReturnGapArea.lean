module

public import MandelbrotArea.RimReturnGapSpread
import Ray.Analytic.Log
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
# An area estimate for derivatives along a protected orbit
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

public lemma pack {X : ℕ → ℂ} {W : ℕ → ℝ}
    (p : 0 ≤ R) (t : 0 ≤ B) (a : ∀ i ∈ I, 0 ≤ W i)
    (b : ∀ i ∈ I, ‖X i‖ ≤ R)
    (l : ∀ i ∈ I, W i ≤ 2*B*R)
    (u : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → W i ≤ B * dist (X i) (X j)) :
    ∑ i ∈ I, W i ^ 2 ≤ (4*B*R)^2 := by
  let Y := fun i ↦ ((2*B:ℝ):ℂ) * X i
  refine Rigidity.Moving.radii_area (X:=Y) (by positivity) a ?_ ?_
  · intro i m
    unfold Y
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith only [l i m,mul_le_mul_of_nonneg_left (b i m) t]
  intro i m j k h
  apply Set.disjoint_left.mpr
  intro z U V
  have D : dist (Y i) (Y j) = 2*B*dist (X i) (X j) := by
    unfold Y
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      dist_eq_norm]
  have T := u j k i m h.ne'
  rw [dist_comm] at T
  linarith only [u i m j k h.ne,T,D,mem_ball.mp U,mem_ball.mp V,
    dist_triangle_left (Y i) (Y j) z]

public theorem Route.area (h : Route c y d n g) (w : Clear c y 1 n g)
    (s : NoShort c n) (p : 0 < d) (k : 0 ≤ A)
    (r : A ≤ ‖mulAt c (g 0) n‖ * ‖deriv g 0‖ * price)
    (u : ‖y‖ ≤ R) (t : ∀ i ∈ I, i < n ∧ ‖(quad c)^[i] (g 0)‖ ≤ R) :
    ∑ i ∈ I, (A * ‖mulAt c (g 0) i‖)^2 ≤ (48*price*‖mulAt c (g 0) n‖*R)^2 := by
  let B := 12*price*‖mulAt c (g 0) n‖
  have L : 0 ≤ B := by unfold B; have := price_pos; positivity
  rw [show 48*price*‖mulAt c (g 0) n‖*R = 4*B*R by unfold B;ring]
  refine pack (X:=fun i ↦ (quad c)^[i] (g 0)) ((norm_nonneg _).trans u) L
    (fun _ _ ↦ by positivity) (fun i m ↦ (t i m).2) ?_
    (fun i m j a e ↦ h.spread w s p r (t i m).1 (t j a).1.le e)
  intro i m
  obtain ⟨F,T⟩ := t i m
  apply (h.spread w s p r F le_rfl F.ne).trans
  rw [h.endAt]
  have H := dist_triangle ((quad c)^[i] (g 0)) 0 y
  rw [dist_zero_right,dist_zero_left] at H
  exact (mul_le_mul_of_nonneg_left (show dist ((quad c)^[i] (g 0)) y ≤ 2*R by
    linarith only [H,T,u]) L).trans_eq (by ring)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
