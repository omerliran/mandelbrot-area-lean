module

public import MandelbrotArea.RimReturnGapNearLabels
public import MandelbrotArea.RimReturnGapNearMass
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
# A single short period captures a positive fraction of a cumulative gain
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

open scoped Classical

public lemma collect {J : Finset ℕ} (s : c ∉ attracting) (d : 0 < δ) (u : J.card < N)
    (w : δ ≤ ∑ i ∈ I, Contacts.gain c i)
    (r : ∑ i ∈ I.filter (fun i ↦ θ ≤ ‖dyn c (i+1)‖), Contacts.gain c i < δ/2)
    (h : ∀ i ∈ I, ‖dyn c (i+1)‖ < θ → ∃ q ∈ J, Hit c i k q b ε) :
    ∃ q ∈ J, ∃ V : Finset ℕ, V ⊆ I ∧
      δ < 2*(N:ℝ)*∑ i ∈ V, Contacts.gain c i ∧
      ∀ i ∈ V, ‖dyn c (i+1)‖ < θ ∧ Hit c i k q b ε := by
  let P := fun i ↦ θ ≤ ‖dyn c (i+1)‖
  let F := I.filter (fun i ↦ ¬ P i)
  have Z : δ/2 < ∑ i ∈ F, Contacts.gain c i := by
    rw [← Finset.sum_filter_add_sum_filter_not I P] at w
    unfold F P at *
    linarith only [w,r]
  let V := fun q ↦ F.filter (fun i ↦ Hit c i k q b ε)
  have L : (∑ i ∈ F, Contacts.gain c i) ≤
      ∑ q ∈ J, ∑ i ∈ V q, Contacts.gain c i := by
    unfold V
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i e
    have U := Finset.mem_filter.mp e
    obtain ⟨q,x,g⟩ := h i U.1 (lt_of_not_ge U.2)
    exact (ite_eq_left g).symm.le.trans (Finset.single_le_sum
      (f:=fun q ↦ if Hit c i k q b ε then Contacts.gain c i else 0)
      (fun _ _ ↦ by split;exact gain_nonneg s _;exact le_rfl) x)
  by_contra! y
  have H (q) (l : q ∈ J) : 2*(N:ℝ)*(∑ i ∈ V q, Contacts.gain c i) ≤ δ := by
    by_contra! v
    have M : V q ⊆ I := fun _ g ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).1
    obtain ⟨i,j,z⟩ := y q l (V q) M v
    obtain ⟨e,f⟩ := Finset.mem_filter.mp j
    exact z (lt_of_not_ge (Finset.mem_filter.mp e).2) f
  have A := Finset.sum_le_sum H
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at A
  have X : (J.card:ℝ) < N := by exact_mod_cast u
  have W := mul_le_mul_of_nonneg_left (Z.trans_le L).le (show 0 ≤ 2*(N:ℝ) by positivity)
  linarith only [A,W,mul_lt_mul_of_pos_right X d]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
