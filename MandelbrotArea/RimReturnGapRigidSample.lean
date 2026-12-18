module

public import MandelbrotArea.RimReturnGapRigidQuotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# A finite quantitative smallness test on any complex disk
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem sample {ι : Type} [DecidableEq ι] {S : Finset ι} {X : ι → ℂ}
    (p : 0 < R) (e : 0 < d) (a : 0 ≤ δ) (b : 0 ≤ A)
    (h : AnalyticOnNhd ℂ f univ) (w : ∀ z ∈ closedBall x R, ‖f z‖ ≤ A)
    (D : ∀ i ∈ S, dist (X i) x ≤ R/32)
    (L : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d*R ≤ dist (X i) (X j))
    (V : ∀ i ∈ S, ‖f (X i)‖ ≤ δ) (u : dist z x ≤ R/32) :
    ‖f z‖ ≤ (1/4:ℝ)^S.card*A + (1+2/d)^S.card*δ := by
  induction S using Finset.induction_on generalizing f A δ with
  | empty =>
    rw [Finset.card_empty,pow_zero,pow_zero,one_mul,one_mul]
    exact (w _ (mem_closedBall.mpr (by linarith only [p,u]))).trans
      (le_add_of_nonneg_right a)
  | @insert i S l ih =>
    have P := Finset.mem_insert_self i S
    have U (j) (m : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem m
    have Y : AnalyticOnNhd ℂ (quotient f (X i) R) univ :=
      fun _ m ↦ analyticAt_const.mul (h _ m).dslope
    have Z (j) (m : j ∈ S) : ‖quotient f (X i) R (X j)‖ ≤ 2/d*δ :=
      quotient_value p e (L _ (U _ m) i P (by rintro rfl; exact l m))
        (V _ (U _ m)) (V _ P)
    have G := ih (show 0 ≤ 2/d*δ by positivity) (show 0 ≤ 4*A by positivity) Y
      (quotient_bound h p w (D _ P)) (fun _ t ↦ D _ (U _ t))
      (fun _ s _ t ↦ L _ (U _ s) _ (U _ t)) Z
    rw [Finset.card_insert_of_notMem l]
    exact (quotient_back p (D _ P) u G (V _ P)).trans (recurse e a S.card A)

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
