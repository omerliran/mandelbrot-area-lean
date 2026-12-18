module

public import MandelbrotArea.RimReturnGapDebitMark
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
# A single projection step bounds a power of the radius ratio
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

public lemma fraction (e : ‖v‖ < 1) (b : Bypass v φ)
    (k : ‖z^2‖ < 1-(1-‖v‖)/4) (l : ‖z^2‖ ≤ 2*‖v‖) (p : 16384 ≤ n) :
    ‖z‖ < 1 ∧ (2*‖z‖ / (1+‖z‖^2))^n ≤ ‖deriv φ 0‖ := by
  have v₀ := norm_nonneg v
  obtain ⟨i,w⟩ := progress (show 0 < 1-(1-‖v‖)/4 by linarith only [v₀])
    (by linarith only [e]) k
  have q : 0 ≤ 2*‖z‖ / (1+‖z‖^2) := by positivity
  have t : 2*‖z‖ / (1+‖z‖^2) ≤ 1 := by linarith only [w,sq_nonneg (1-‖v‖)]
  refine ⟨i,?_⟩
  rcases le_total (1/16:ℝ) ‖v‖ with u|u
  · exact away_zero q t (norm_nonneg _) u b.low b.loss (by linarith only [w]) p
  apply near_zero q t _ u b.low p
  have D := pow_le_pow_left₀ q (div_le_self (by positivity : 0 ≤ 2*‖z‖)
    (le_add_of_nonneg_right (sq_nonneg ‖z‖))) 2
  rw [norm_pow] at l
  linarith only [D,l]

public theorem debit_power {U V : Set ℂ}
    (P : Projection c U F) (H : V ⊆ U)
    (a : AnalyticOnNhd ℂ g Renorm.disk) (u : MapsTo g Renorm.disk U)
    (e : v ∈ Renorm.disk) (d : g v = c)
    (y : w ∈ Renorm.disk) (q : ‖w‖ ≤ ‖v‖/16) (x : g w ∉ V)
    (b : Bypass v φ) (l : 16384 ≤ n) :
    ∃ G, Projection c V G ∧
      ‖deriv G 0‖ ^ n ≤ ‖deriv F 0‖ ^ n * ‖deriv φ 0‖ := by
  have r := mem_ball_zero_iff.mp e
  have Z := mapsTo_mobius r
  have j : AnalyticOnNhd ℂ (g ∘ mobius v) Renorm.disk :=
    fun _ h ↦ (a _ (Z h)).comp (mob_ana r _ h)
  obtain ⟨f,m,t⟩ := P.lifts _ j (by rw [comp_apply,mobius_zero,d]) (u.comp Z)
  obtain ⟨z,S⟩ := IsAlgClosed.exists_pow_nat_eq (f (mobius v w)) (by decide : 0 < (2:ℕ))
  have Y : ‖z^2‖ ≤ ‖mobius v w‖ := by rw [S]; exact m.shrink (Z y)
  obtain ⟨i,k⟩ := fraction r b (Y.trans_lt (Chronology.margin r (by linarith only [r,q])))
    (Y.trans (close r q)) l
  have D : F (z^2) ∉ V := by
    rw [S,t _ (Z y),comp_apply,mobius_mobius r (mem_ball_zero_iff.mp y)]
    exact x
  obtain ⟨G,M⟩ := (restrict P H).descend i D
  refine ⟨_,G,?_⟩
  rw [M,mul_pow]
  exact mul_le_mul_of_nonneg_left k (by positivity)

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
