module

public import MandelbrotArea.LandingAnnulus
public import MandelbrotArea.CubicOrbit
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
# Arbitrarily high powers of the distance at a return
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

public lemma Fast.rate (d : Fast c r A) (s : InfiniteReturns c) (u : 0 < r)
    (a : (2*10^60)^p ≤ A) (b : ‖dyn c q‖ ≤ A) (l : 0 < q)
    (v : size c q < r) :
    r^p < ((q:ℝ)+1)^3 * size c q^p * ‖dyn c q‖ := by
  obtain ⟨j,_,m,t,_,e⟩ := d.descend s a b l v
  calc
    r^p = 1*r^p := by ring
    _ ≤ (((j:ℝ)+1)^3 * ‖dyn c j‖) * size c j^p :=
      mul_le_mul (cubic (no_short s _)) (pow_le_pow_left₀ u.le t p) (by positivity)
        (by positivity)
    _ = ((j:ℝ)+1)^3 * (size c j^p * ‖dyn c j‖) := by ring
    _ < ((j:ℝ)+1)^3 * (size c q^p * ‖dyn c q‖) :=
      mul_lt_mul_of_pos_left e (by positivity)
    _ ≤ ((q:ℝ)+1)^3 * (size c q^p * ‖dyn c q‖) := by
      have := (size_pos s l)
      gcongr
    _ = _ := by ring

/-- Absence of bounded preimages gives an obstruction uniform in time.
One constant works at all positive return times with a chosen derivative cap. -/
public theorem power (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (K : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ‖dyn c q‖ ≤ K →
      C ≤ ((q:ℝ)+1)^3 * size c q^p * ‖dyn c q‖ := by
  obtain ⟨r,u,f⟩ := fast_of_failure d
    (by positivity : 0 < max K ((2*10^60)^p))
  refine ⟨r^p,by positivity,fun q l b ↦ ?_⟩
  rcases lt_or_ge (size c q) r with v|v
  · exact (f.rate s u (le_max_right _ _) (b.trans (le_max_left _ _)) l v).le
  calc
    r^p = 1*r^p := by ring
    _ ≤ (((q:ℝ)+1)^3 * ‖dyn c q‖) * size c q^p :=
      mul_le_mul (cubic (no_short s _)) (pow_le_pow_left₀ u.le v p) (by positivity)
        (by positivity)
    _ = _ := by ring

end Landing

end
end MandelbrotArea.Periods.Ramified
