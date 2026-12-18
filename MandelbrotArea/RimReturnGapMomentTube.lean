module

public import MandelbrotArea.RimReturnGapMomentContact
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
# Uniform control of normalized offsets on a concentric pullback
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma through (h : Hit c n m R g v) (u : n-m ≤ k) (t : k ≤ n) :
    let y := (quad c)^[k-(n-m)] ∘ g
    Expansion.Pullback c (critical n c) (n-k) R y ∧ y 0 = critical k c ∧
      ‖dyn c n‖ * ‖deriv y 0‖ = R*‖dyn c k‖ := by
  let y := (quad c)^[k-(n-m)] ∘ g
  have W : Expansion.Pullback c (critical n c) (n-k) R y := by
    have l := h.prior
    unfold y
    rw [show k-(n-m) = m-(n-k) by omega]
    exact Backward.through h.chart (by omega)
  have V : y 0 = critical k c := by
    unfold y
    rw [comp_apply,h.base,critical_eq,critical_eq,← iterate_add_apply,
      Nat.sub_add_cancel u]
  refine ⟨W,V,?_⟩
  have S := W.slope origin
  rw [V,mulAt] at S
  have Z := dyn_add c k (n-k)
  rw [Nat.sub_add_cancel t,(state c _ _).2.deriv] at Z
  change ‖dyn c n‖ * ‖deriv y 0‖ = _
  rw [Z,norm_mul,mul_right_comm,S]

public lemma tube (s : c ∉ attracting) (h : Hit c n m R g v) (e : 0 < δ)
    (u : n-m ≤ k) (t : k ≤ n) (b : ‖x‖ ≤ 1-δ) :
    ‖offset c (n-m) k (g x)‖ * (δ^2 * ‖dyn c n‖ / R) ≤ 1 := by
  let y := (quad c)^[k-(n-m)] ∘ g
  obtain ⟨W,V,Z⟩ := through h u t
  have K : δ ≤ 1-‖x‖ := by linarith only [b]
  have L : ‖x‖ < 1 := by linarith only [b,e]
  have G := Univalent.growth W.ana W.inj L
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr L) _),V] at G
  have D : ‖y x - critical k c‖ * δ^2 ≤ ‖deriv y 0‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le K 2) (norm_nonneg _)).trans
      (G.trans (mul_le_of_le_one_right (norm_nonneg _) L.le))
  have T := norm_pos_iff.mpr (Signed.regular s k)
  rw [offset,norm_div,div_mul_div_comm,div_le_iff₀ (mul_pos T h.chart.pos),one_mul]
  change ‖y x - critical k c‖ * _ ≤ _
  rw [← mul_assoc,mul_comm _ ‖dyn c n‖,mul_comm _ R,← Z]
  exact mul_le_mul_of_nonneg_left D (norm_nonneg _)

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
