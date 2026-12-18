module

public import MandelbrotArea.RimReturnGapVisitMesh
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
# Either a large individual contribution or weak contacts throughout an annulus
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

public theorem weak (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ d ε : ℝ, 0 < d → 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B → j < n →
      ‖critical j c‖ ≤ C*‖critical n c‖ → ¬Large c n j (2*T) K →
      ∀ L ∈ Icc (T+d) (2*T), ∃ m ≤ j, ∃ R g v, Hit c n m R g v ∧
        (L-d)*‖critical n c‖ < dist (critical m c) (critical n c) ∧ R ≤ L*‖critical n c‖ ∧
        ‖critical n c‖*‖dyn c m‖ < ε := by
  obtain ⟨T,t,H⟩ := sweep b a
  obtain ⟨δ,y,S⟩ := separated b
  refine ⟨T,t,?_⟩
  intro d ε p q
  obtain ⟨N,V⟩ := capacity (2*T) (mul_pos y q)
  obtain ⟨e,z,M⟩ := mesh p N
  obtain ⟨K,k,U⟩ := H _ z
  refine ⟨K,k,?_⟩
  intro c n j s h l w f L r
  have o := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨A,X,Y⟩ := M L
  have G (i) : A i ∈ Ioc T (2*T) :=
    ⟨by linarith only [(X i).1,r.1,z],(X i).2.trans r.2⟩
  choose m u g v P Q using (fun i ↦ U s h l w f (A i) (G i))
  have J (i) : (L-d)*‖critical n c‖ < dist (critical (m i) c) (critical n c) :=
    (mul_le_mul_of_nonneg_right (by linarith only [(X i).1]) o.le).trans_lt (Q i)
  have Z (i) := mul_le_mul_of_nonneg_right (X i).2 o.le
  by_contra! B₀
  have D (i) := B₀ _ (u i) _ _ _ (P i) (J i) (Z i)
  have E (i k) (e : i < k) :
      δ*ε*‖critical n c‖ ≤ dist (critical (m i) c) (critical (m k) c) := by
    have L := mesh_order o (Y _ _ e) (P i) (P k) (Q k)
    rw [dist_comm]
    apply le_trans _ (S s h (P k) (P i) L)
    linarith only [mul_le_mul_of_nonneg_left (D i) (mul_pos y o).le]
  have R := V (fun i ↦ critical (m i) c) (a:=critical n c) o
    (fun i ↦ (P i).interior.le.trans (mul_le_mul_of_nonneg_right (G i).2 o.le))
    (fun i k x ↦ (lt_or_gt_of_ne x).elim (E _ _) (fun v ↦ by rw [dist_comm]; exact E _ _ v))
  rw [Fintype.card_fin] at R
  omega

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
