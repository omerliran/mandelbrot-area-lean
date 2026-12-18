module

public import MandelbrotArea.RimReturnGapChronologyMark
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
# A debit for each new puncture using only the older omissions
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem debit {U V : Set ℂ}
    (P : Projection c U F) (H : V ⊆ U) (r : ρ ≤ ‖deriv F 0‖)
    (a : AnalyticOnNhd ℂ g Renorm.disk) (u : MapsTo g Renorm.disk U)
    (e : v ∈ Renorm.disk) (d : g v = c)
    (y : w ∈ Renorm.disk) (q : ‖w‖ ≤ 1/16) (x : g w ∉ V) :
    ∃ G, Projection c V G ∧
      ρ * (1-‖v‖)^2 ≤ 128 * (‖deriv F 0‖ - ‖deriv G 0‖) := by
  have b := mem_ball_zero_iff.mp e
  have Z := mapsTo_mobius b
  have j : AnalyticOnNhd ℂ (g ∘ mobius v) Renorm.disk :=
    fun _ l ↦ (a _ (Z l)).comp (mob_ana b _ l)
  obtain ⟨f,m,t⟩ := P.lifts _ j (by rw [comp_apply,mobius_zero,d]) (u.comp Z)
  obtain ⟨z,S⟩ := IsAlgClosed.exists_pow_nat_eq (f (mobius v w)) (by decide : 0 < (2:ℕ))
  have v₀ := norm_nonneg v
  obtain ⟨i,k⟩ := progress (show 0 < 1-(1-‖v‖)/4 by linarith only [v₀])
    (by linarith only [b]) (show ‖z^2‖ < 1-(1-‖v‖)/4 from
      S ▸ (m.shrink (Z y)).trans_lt (margin b q))
  have D : F (z^2) ∉ V := by
    rw [S,t _ (Z y),comp_apply,mobius_mobius b (mem_ball_zero_iff.mp y)]
    exact x
  obtain ⟨G,M⟩ := (restrict P H).descend i D
  refine ⟨_,G,?_⟩
  rw [M]
  linarith only [mul_le_mul_of_nonneg_left k (norm_nonneg (deriv F 0)),
    mul_le_mul_of_nonneg_right r (sq_nonneg (1-‖v‖))]

public theorem Strip.debit (t : Strip c n (i+1) R g) (p : 0 < R) (q : 0 < ρ)
    (P : Projection c (punctures c R ρ (n-(i+1))) F) (r : ρ ≤ ‖deriv F 0‖)
    (e : v ∈ Renorm.disk) (d : g v = c)
    (l : 64*‖critical n c‖ < ‖deriv (terminal c n (i+1) g) 0‖) :
    ∃ G, Projection c (punctures c R ρ (n-i)) G ∧
      ρ * (1-‖v‖)^2 ≤ 128 * (‖deriv F 0‖ - ‖deriv G 0‖) := by
  have z := t.before
  rw [← t.final_value] at l
  obtain ⟨w,y,u,x⟩ := mark t.final_ana t.simple l
  rw [show n-i = n-(i+1)+1 by omega]
  exact Chronology.debit P (next_subset _ _ _ _) r t.ana (t.maps_into p q) e d y u
    (fun t ↦ t.2 _ (Nat.lt_succ_self _) x)

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
