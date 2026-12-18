module

public import MandelbrotArea.RimReturnGapVisitRate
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
# A single large derivative contribution or contacts at each prescribed radius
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Large (c : ℂ) (n j : ℕ) (T K : ℝ) : Prop :=
  ∃ i m : ℕ, m ≤ j ∧ i+1 = n-m ∧
    ‖critical i c‖ * ‖dyn c n‖ ≤ K * (‖critical n c‖ * ‖dyn c i‖) ∧
    ∃ R g v, Hit c n m R g v ∧ R ≤ T*‖critical n c‖

public lemma Hit.large (h : Hit c n m R g v) (s : c ∉ attracting) (l : m ≤ j)
    (q : R ≤ T*‖critical n c‖) (t : 0 < δ) (u : δ ≤ 1-‖v‖) :
    Large c n j T (2*T/δ^2) := by
  have b := h.prior
  have w : n-m-1+1 = n-m := by omega
  refine ⟨_,m,l,w,?_,R,g,v,h,q⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos t)]
  linarith only [h.rate s w,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c (n-m-1))),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le u 2)
      (mul_nonneg (norm_nonneg (critical (n-m-1) c)) (norm_nonneg (dyn c n)))]

public theorem sweep (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B → j < n →
      ‖critical j c‖ ≤ C*‖critical n c‖ → ¬Large c n j (2*T) K →
      ∀ L ∈ Ioc T (2*T), ∃ m ≤ j, ∃ g v, Hit c n m (L*‖critical n c‖) g v ∧
        (L-ε)*‖critical n c‖ < dist (critical m c) (critical n c) := by
  obtain ⟨T,t,H⟩ := located b a
  have l := one_pos.trans_le t
  refine ⟨T,t,?_⟩
  intro ε e
  let δ := ε/(2*T)
  have p : 0 < δ := by unfold δ;positivity
  refine ⟨2*(2*T)/δ^2,by positivity,?_⟩
  intro c n j s h y z w L r
  have D := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨m,u,g,v,U⟩ := H s h y z (mul_lt_mul_of_pos_right r.1 D)
  refine ⟨m,u,g,v,U,?_⟩
  have G := mul_le_mul_of_nonneg_right r.2 D.le
  have N : 1-‖v‖ < δ := lt_of_not_ge (fun x ↦ w (U.large s u G p x))
  rw [U.radius]
  have E := mul_lt_mul_of_pos_left N U.chart.pos
  have Q := mul_le_mul_of_nonneg_right G p.le
  have V : 2*T*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [E,Q,congrArg (fun a ↦ a*‖critical n c‖) V]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
