module

public import MandelbrotArea.RimReturnGapVisitCompare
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
# Two-sided separation at all contact times regardless of their radii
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

@[expose] public def Point (c : ℂ) (n i : ℕ) : Prop :=
  ∃ R g v, Hit c n i R g v

public lemma Point.prior (p : Point c n i) : i < n := by
  obtain ⟨_,_,_,h⟩ := p
  exact h.prior

public theorem spacing (b : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n i j : ℕ}, c ∉ attracting → Shielded c n B →
      Point c n i → Point c n j → i ≠ j →
      ‖critical n c‖^2 * ‖dyn c i‖ ≤ K * dist (critical i c) (critical j c) := by
  obtain ⟨δ,d,H⟩ := injective b
  refine ⟨64/δ,by positivity,?_⟩
  intro c n i j s h x y e
  obtain ⟨R,g,v,U⟩ := x
  obtain ⟨r,F,w,V⟩ := y
  have r₀ := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have p := mul_pos d (sq_pos_of_pos r₀)
  have X := H s h U.prior.le
  have Y := H s h V.prior.le
  rw [div_mul_eq_mul_div,le_div_iff₀ d]
  rcases lt_or_gt_of_ne e with l|l
  · have J := U.separates V l (inverse s p Y)
    linarith only [J,compare s p X Y l]
  rw [dist_comm]
  linarith only [V.separates U l (inverse s p X),dist_nonneg (x:=critical j c) (y:=critical i c)]

public theorem square (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ} {I : Finset ℕ}, c ∉ attracting → Shielded c n B →
      (∀ i ∈ I, Point c n i ∧ dist (critical i c) (critical n c) ≤ T*‖critical n c‖) →
      ∑ i ∈ I, (‖critical n c‖*‖dyn c i‖)^2 ≤ K := by
  obtain ⟨M,u,H⟩ := spacing b
  let A := 128*(B*scaleCost)*B*(1+T)^2
  let L := max M A
  have Q := one_pos.trans_le t
  have E : M ≤ L := le_max_left _ _
  have Y := u.trans_le E
  refine ⟨(4*L*T)^2,by positivity,?_⟩
  intro c n I s h f
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have U (i) (e : i ∈ I) : ‖critical n c‖*‖dyn c i‖ ≤ L := by
    obtain ⟨x,y⟩ := f i e
    have a : ‖critical i c‖ ≤ (1+T)*‖critical n c‖ := by
      rw [dist_eq_norm] at y
      linarith only [norm_sub_norm_le (critical i c) (critical n c),y]
    have z := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [mul_pow] at z
    have Z := (PhaseHull.standard s b h).slope s x.prior.le z
    rw [Real.sqrt_sq (norm_nonneg _)] at Z
    exact Z.trans (le_max_right _ _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos r)
  rw [Finset.mul_sum,← mul_pow,mul_comm ‖critical n c‖,mul_assoc]
  simp_rw [← mul_pow,← mul_assoc ‖critical n c‖,← sq]
  apply Gap.pack (X:=fun i ↦ critical i c-critical n c) (by positivity) Y.le
    (fun _ _ ↦ by positivity)
  · intro i m
    rw [← dist_eq_norm];exact (f _ m).2
  · intro i m
    linarith only [mul_le_mul_of_nonneg_left (U i m) r.le,
      mul_le_mul_of_nonneg_right t (mul_pos Y r).le,mul_pos Y r]
  intro i m j q o
  rw [dist_sub_right]
  exact (H s h (f _ m).1 (f _ q).1 o).trans (mul_le_mul_of_nonneg_right E dist_nonneg)

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
