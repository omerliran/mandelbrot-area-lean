module

public import MandelbrotArea.SurgeryAngularMode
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
# The distributed cost also controls radial displacement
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


public lemma positive (v : J ⊆ Circuit.near c n D) (y : J.Nonempty) :
    0 < Layer.mass n J := by
  obtain ⟨G,h⟩ := y
  exact (one_pos.trans_le (times_one (Circuit.mem_near.mp (v h)).1)).trans_le
    (Finset.single_le_sum (f:=times n) (fun G _ ↦ times_nonneg n G) h)

public lemma overhead_nonneg (q : 0 ≤ R) (h : 0 ≤ d) (c : ℂ) (C : ℝ) (n : ℕ)
    (J : Finset (↑components)) : 0 ≤ overhead c C n R d J := by
  rw [overhead,Layer.loss]
  have k := zero_le_one.trans (cost_one c C n R)
  exact add_nonneg (by positivity) (total_nonneg _ _ h _)

public lemma surcharge_nonneg (n : ℕ) (H : ↑components) (J : Finset (↑components)) :
    0 ≤ surcharge n H J := by
  rw [surcharge]
  split
  · exact le_rfl
  exact Real.log_nonneg (one_le_pow₀ (by simp))

public lemma lower (p : 0 ≤ R) (c : ℂ) (C : ℝ) (n : ℕ) (D : ℝ) (J : Finset (↑components)) :
    Layer.mass n J * radial c n D J ≤ costSum c C n R D J := by
  rw [Layer.mass,Finset.sum_mul,costSum]
  apply Finset.sum_le_sum
  intro G _
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg
    (overhead_nonneg p dist_nonneg _ _ _ _) (surcharge_nonneg _ _ _))) (times_nonneg n G)

public lemma depth (s : c ∉ attracting) (b : D ≤ R)
    (v : J ⊆ Circuit.near c n D) (y : J.Nonempty)
    (g : (N:ℝ) * costSum c C n R D J ≤ (Layer.mass n J)^2) :
    N * radial c n D J ≤ Layer.mass n J := by
  have p := positive v y
  obtain ⟨G,h⟩ := y
  have q := ((center_dist_pos s G).trans_le (Circuit.mem_near.mp (v h)).2).le.trans b
  apply le_of_mul_le_mul_left _ p
  linarith only [g,mul_le_mul_of_nonneg_left (lower q c C n D J) (Nat.cast_nonneg (α:=ℝ) N)]

end Angular

end
end MandelbrotArea.Periods.Surgery
