module

public import MandelbrotArea.RimReturnGapDebitMerge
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
# One early preimage suffices with a logarithmic loss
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

public lemma origin_log (s : c ∉ attracting) (e : ‖c‖ ≤ 2) (z : 0 < dist x c)
    (u : dist x c ≤ 1/8) :
    x ≠ 0 ∧ |Real.log (dist x c / dist x 0)| ≤ Real.log (3 / dist x c) := by
  rw [dist_zero_right]
  have E : dist x c ≤ ‖x‖ := by
    rw [dist_eq_norm] at *
    linarith only [norm_sub_norm_le c x, outside_small s, u, norm_sub_rev x c]
  have U : ‖x‖ ≤ 3 := by
    rw [dist_eq_norm] at u
    linarith only [norm_sub_norm_le x c,e,u]
  have y := z.trans_le E
  refine ⟨norm_pos_iff.mp y,?_⟩
  rw [abs_of_nonpos (Real.log_nonpos (div_pos z y).le ((div_le_one y).mpr E)),
    ← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos y z) (div_le_div_of_nonneg_right U z.le)

public theorem Spacing.isolated (sp : Spacing c n ρ) (s : c ∉ attracting)
    (e : ‖c‖ ≤ 2) (d : 0 < r) (l : m ≤ n)
    (w : ∀ i, n-m ≤ i → i < n → ‖critical n c‖+r ≤ ‖critical i c‖)
    (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (b : ρ*‖dyn c n‖ ≤ A)
    (i₀ : i < m) (X : (quad c)^[i] x = 0) (u : dist x c ≤ 1/8) :
    r ≤ Gap.price * (A * (2112 * dist x c * (Real.log (3/dist x c) + 12) / ρ)^k) := by
  have p := sp.positive
  obtain ⟨j,H⟩ := origin_log s e (p.trans_le (sp.distance i (i₀.trans_le l) x X)) u
  have A₀ := (mul_nonneg p.le (norm_nonneg _)).trans b
  have G := Gap.price_pos
  apply (sp.pair s d l w o a b i₀ (by omega : 0 < m) X rfl j).trans
  gcongr

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
