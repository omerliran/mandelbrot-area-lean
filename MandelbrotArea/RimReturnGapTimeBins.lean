module

public import MandelbrotArea.RimReturnGapTimeScale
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
# Fixed-factor visits and gaps shorter than a prescribed fraction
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma bins (h : ∀ i ∈ I, i ≤ n) (p : 0 < m) (u : m < I.card) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧ m*(j-i) < n+1 := by
  let z := fun i : ℕ ↦ m*i/(n+1)
  have H : MapsTo z (I : Set ℕ) (↑(Finset.range m) : Set ℕ) := by
    intro i d
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (h _ d)) p)
  have W {i j} (x : i ∈ I) (y : j ∈ I) (l : i < j) (e : z i = z j) :
      ∃ i ∈ I, ∃ j ∈ I, i < j ∧ m*(j-i) < n+1 := by
    refine ⟨i,x,j,y,l,?_⟩
    have J := Nat.lt_div_mul_add (a:=m*j) (Nat.succ_pos n)
    unfold z at e
    rw [← e,Nat.succ_eq_add_one n] at J
    rw [Nat.mul_sub]
    have K := Nat.div_mul_le_self (m*i) (n+1)
    omega
  obtain ⟨i,x,j,y,l,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.range m).card < I.card by simpa using u) H
  exact (lt_or_gt_of_ne l).elim (fun w ↦ W x y w e) (fun w ↦ W y x w e.symm)

@[expose] public def At (c : ℂ) (n : ℕ) (T : ℝ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, i ≤ n ∧ ‖critical i c‖ ≤ T*‖critical n c‖

@[expose] public def Early (c : ℂ) (n m : ℕ) (T : ℝ) : Prop :=
  ∃ i : ℕ, m*(i+1) < n+1 ∧ ‖critical i c‖ ≤ T*‖critical n c‖

public lemma Early.mono (h : Early c n m T) (l : j ≤ m) (u : T ≤ L) : Early c n j L := by
  obtain ⟨i,k,t⟩ := h
  exact ⟨i,(Nat.mul_le_mul_right _ l).trans_lt k,
    t.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))⟩

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
