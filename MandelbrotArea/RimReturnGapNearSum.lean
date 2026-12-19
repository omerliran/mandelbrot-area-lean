module

public import MandelbrotArea.RimReturnGapNearProgression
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
# Removing the initial part of a cumulative gain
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

public lemma gain_sum (s : c ∉ attracting) (l₀ : l ≤ k)
    (u : ∀ i ∈ I, l < i ∧ i ≤ k) :
    (1+∑ i ∈ I, Contacts.gain c i)*proximity c k ≤ proximity c l := by
  induction I using Finset.strongInductionOn generalizing k with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|v
    · rw [Finset.sum_empty,add_zero,one_mul]
      exact proximity_mono c l₀
    let n := I.max' v
    have m : n ∈ I := Finset.max'_mem I v
    obtain ⟨a,b⟩ := u _ m
    have h := ih (I.erase n) (Finset.erase_ssubset m)
      (k:=n-1) (by omega) (fun i y ↦ by
        obtain ⟨d,j⟩ := Finset.mem_erase.mp y
        have z : i ≤ n := Finset.le_max' _ _ j
        exact ⟨(u i j).1,by omega⟩)
    have W := Finset.sum_nonneg (s:=I) (fun i _ ↦ gain_nonneg s i)
    apply le_trans (mul_le_mul_of_nonneg_left (proximity_mono c b)
      (add_nonneg zero_le_one W))
    rw [← Finset.sum_erase_add _ _ m]
    have F := Finset.sum_nonneg (s:=I.erase n) (fun i _ ↦ gain_nonneg s i)
    have D := proximity_mono c (Nat.sub_le n 1)
    have H : Contacts.gain c n * proximity c n = proximity c (n-1) - proximity c n := by
      rw [Contacts.gain,sub_mul,one_mul,div_mul_cancel₀ _ (proximity_pos s n).ne']
    linarith only [H,h,mul_le_mul_of_nonneg_left D F]

public lemma early (s : c ∉ attracting) (p : 0 ≤ δ)
    (u : ∀ i ∈ I, l < i ∧ proximity c l ≤ (1+δ)*proximity c i) :
    (∑ i ∈ I, Contacts.gain c i) ≤ δ := by
  rcases I.eq_empty_or_nonempty with rfl|v
  · rwa [Finset.sum_empty]
  let n := I.max' v
  obtain ⟨m,e⟩ := u _ (Finset.max'_mem _ v)
  have W := gain_sum s m.le (I:=I) (fun i j ↦ ⟨(u i j).1,Finset.le_max' _ _ j⟩)
  have D := le_of_mul_le_mul_right (W.trans e) (proximity_pos s n)
  linarith only [D]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
