module

public import MandelbrotArea.RimReturnGapSpacing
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
# An inverse-derivative area budget over all precritical generations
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

namespace Guided
variable {X : ℕ → ℂ} {d₀ : ℕ → ℕ}

/-- The finite list may include different depths and several roots
of the same depth. -/
public theorem root_area (h : Guided c n k L η) (p : 0 ≤ R)
    (b : ∀ i ∈ I, ‖X i‖ ≤ R)
    (e : ∀ i ∈ I, 0 < d₀ i ∧ d₀ i ≤ k+1 ∧ (quad c)^[d₀ i] (X i) = 0)
    (a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → X i ≠ X j) :
    ∑ i ∈ I, (L / ‖mulAt c (X i) (d₀ i)‖)^2 ≤ (32*R)^2 := by
  have P := h.pos
  have Q (i) (m : i ∈ I) : 0 < ‖mulAt c (X i) (d₀ i)‖ := by
    obtain ⟨_,q,r⟩ := e i m
    obtain ⟨f,Y,o⟩ := h.inverse q r
    have D := Y.slope origin
    rw [o] at D
    exact pos_of_mul_pos_left (Y.pos.trans_eq D.symm) (norm_nonneg _)
  rw [show 32*R=4*8*R by ring]
  apply pack (X:=X) p (by norm_num) (fun _ _ ↦ by positivity) b
  · intro i m
    obtain ⟨t,q,r⟩ := e i m
    rw [div_le_iff₀ (Q i m)]
    linarith only [h.floor q t r,
      mul_le_mul_of_nonneg_right (b i m) (Q i m).le,mul_nonneg p (Q i m).le]
  intro i m j v l
  obtain ⟨_,q,r⟩ := e i m
  obtain ⟨_,u,w⟩ := e j v
  rw [div_le_iff₀ (Q i m)]
  linarith only [h.spacing q r (u.trans h.short) w (a i m j v l)]

public theorem root_count (h : Guided c n k L η) (p : 0 < T) (q : 0 < D)
    (b : ∀ i ∈ I, ‖X i‖ ≤ T*L)
    (e : ∀ i ∈ I, 0 < d₀ i ∧ d₀ i ≤ k+1 ∧ (quad c)^[d₀ i] (X i) = 0)
    (a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → X i ≠ X j)
    (t : ∀ i ∈ I, ‖mulAt c (X i) (d₀ i)‖ ≤ D) :
    (I.card : ℝ) ≤ (32*T*D)^2 := by
  have P := h.pos
  have V := h.root_area (mul_pos p P).le b e a
  have M : (I.card:ℝ)*(L/D)^2 ≤ ∑ i ∈ I, (L / ‖mulAt c (X i) (d₀ i)‖)^2 := by
    have H (i) (m : i ∈ I) : (L/D)^2 ≤ (L / ‖mulAt c (X i) (d₀ i)‖)^2 := by
      have W := e i m
      obtain ⟨f,Y,o⟩ := h.inverse W.2.1 W.2.2
      have E := Y.slope origin
      rw [o] at E
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left P.le
        (pos_of_mul_pos_left (Y.pos.trans_eq E.symm) (norm_nonneg _)) (t i m)) _
    simpa using Finset.sum_le_sum H
  apply le_of_mul_le_mul_right _ (show 0 < (L/D)^2 by positivity)
  exact (M.trans V).trans_eq (by field_simp)

end Guided

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
