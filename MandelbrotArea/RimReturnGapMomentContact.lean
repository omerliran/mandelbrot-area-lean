module

public import MandelbrotArea.RimReturnGapMomentCross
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
# Signed slope constraint along a radial contact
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

public theorem contact (s : c ∉ attracting) (p : 0 < ε)
    (h : Hit c n m R g v) (l : i+1 = n-m) (b : 16*squares c i n ≤ ε^2) :
    ∃ q, i+1 ≤ q ∧ q ≤ n ∧ ∃ t ∈ Ioc (0:ℝ) 1,
      ‖dyn c n + (t:ℂ) * ((critical m c - critical n c) * tail c q n)‖ ≤
        2*ε*t*dist (critical m c) (critical n c) := by
  let I := _root_.segment ℝ (0:ℂ) v
  have U : I ⊆ Renorm.disk := (convex_ball _ _).segment_subset origin h.inside
  have C : IsPreconnected (g '' I) :=
    (convex_segment (𝕜:=ℝ) (0:ℂ) v).isPreconnected.image g (h.chart.ana.continuousOn.mono U)
  have K : critical (i+1) c ∈ g '' I := ⟨0,left_mem_segment _ _ _, by rw [l,h.base]⟩
  have A : c ∈ g '' I := ⟨v,right_mem_segment _ _ _,h.reaches⟩
  have D := h.prior
  obtain ⟨_,⟨x,X,rfl⟩,q,f,r,d,u⟩ := cross s p (by omega : i < n) b C K A
  have H := h.chart.solves x (U X)
  have E := h.chart.solves v h.inside
  rw [h.reaches,← critical_eq] at E
  rw [show I = _ by exact segment_eq_image ℝ (0:ℂ) v] at X
  obtain ⟨t,t₀,rfl⟩ := X
  simp only [smul_zero,zero_add,Complex.real_smul] at H d u
  have V : offset c (i+1) n (g ((t:ℂ) * v)) =
      ((t:ℂ) * (critical m c - critical n c)) / dyn c n := by
    rw [offset,show n-(i+1) = m by omega,H,E]
    ring
  rw [V] at d u
  have Z : (t:ℂ) * (critical m c - critical n c) ≠ 0 := by
    intro j
    simp [j] at d
  have w : 0 < t := t₀.1.lt_of_ne (by rintro rfl; simp at Z)
  refine ⟨q,f,r,t,⟨w,t₀.2⟩,?_⟩
  rw [inv_div] at u
  have e := mul_le_mul_of_nonneg_right u (norm_nonneg ((t:ℂ) * (critical m c - critical n c)))
  rw [← norm_mul,add_mul,div_mul_cancel₀ _ Z,
    show tail c q n * ((t:ℂ) * (critical m c - critical n c)) =
      (t:ℂ) * ((critical m c - critical n c) * tail c q n) by ring,
    norm_mul (t:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos w,← mul_assoc (2*ε),← dist_eq_norm] at e
  exact e

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
