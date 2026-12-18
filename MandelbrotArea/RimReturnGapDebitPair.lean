module

public import MandelbrotArea.RimReturnGapDebitLog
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
# Two early precritical points limit clearance at the end of an orbit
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

public theorem Spacing.half (sp : Spacing c n ρ) (p : 0 < R) (l : m ≤ n) :
    ∃ F, Projection c (punctures c R ρ m) F ∧ MapsTo F (ball 0 (1/2)) (punctures c R ρ m) := by
  have h := sp.positive
  exact finite_avoidance (by norm_num) (by norm_num) h (sp.safe p l)
    (by positivity : 0 < 2+R+ρ+2*‖c‖) (fun _ r ↦ mem_ball.mpr r.1)

public theorem Spacing.pair (sp : Spacing c n ρ) (s : c ∉ attracting)
    (d : 0 < r) (l : m ≤ n)
    (w : ∀ i, n-m ≤ i → i < n → ‖critical n c‖+r ≤ ‖critical i c‖)
    (o : 16384 ≤ k) (a : 256*scaleCost*‖critical n c‖ ≤ A)
    (b : ρ*‖dyn c n‖ ≤ A)
    (i₀ : i < m) (j₀ : j < m) (X : (quad c)^[i] x = 0) (Y : (quad c)^[j] y = 0)
    (u : x ≠ y) :
    r ≤ Gap.price * (A*
      (2112 * dist x c * (|Real.log (dist x c/dist x y)|+12) / ρ)^k) := by
  obtain ⟨F,P,H⟩ := sp.half (by positivity : 0 < ‖critical n c‖+r) l
  have U (z) (e : z ∈ ball (0:ℂ) (1/2)) : F z ≠ x := by
    intro t
    exact (H e).2 i i₀ (by rwa [t])
  have V (z) (e : z ∈ ball (0:ℂ) (1/2)) : F z ≠ y := by
    intro t
    exact (H e).2 j j₀ (by rwa [t])
  have J := log_pair (fun _ e ↦ P.ana _ (ball_subset_ball (by norm_num) e))
    P.at_zero U V (dist_pos.mpr u)
  have p := sp.positive
  have Z := (mul_nonneg p.le (norm_nonneg _)).trans b
  have G := Gap.price_pos
  apply (sp.interval s d l w P o a b).trans
  gcongr

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
