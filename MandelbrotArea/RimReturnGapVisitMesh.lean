module

public import MandelbrotArea.RimReturnGapVisitSweep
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
# Sampling contacts in an arbitrary interval of radii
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

public lemma mesh (p : 0 < d) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, ∃ F : Fin (N+1) → ℝ,
      (∀ i, L-d+ε ≤ F i ∧ F i ≤ L) ∧ (∀ i j, i < j → F i + ε ≤ F j) := by
  let ε := d/((N:ℝ)+1)
  have z : 0 < ε := by unfold ε;positivity
  refine ⟨ε,z,?_⟩
  intro L
  refine ⟨fun i ↦ L-d+((i.val:ℝ)+1)*ε,?_,?_⟩
  · intro i
    have t : i.val ≤ N := by omega
    have X : (i.val:ℝ) ≤ N := by exact_mod_cast t
    have M : ((N:ℝ)+1)*ε = d := mul_div_cancel₀ _ (by positivity)
    constructor <;> linarith only [M,mul_le_mul_of_nonneg_right X z.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) z.le]
  intro i j u
  have x : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from u)
  linarith only [mul_le_mul_of_nonneg_right x z.le]

public lemma ordered (h : Hit c n i R g v) (u : Hit c n j r F w)
    (p : R ≤ dist (critical j c) (critical n c)) : j < i := by
  rcases lt_trichotomy i j with l|l|l
  · exact (h.interior.not_ge (p.trans (u.interior.le.trans (h.order u l)))).elim
  · subst j;exact (h.interior.not_ge p).elim
  exact l

public lemma mesh_order (p : 0 < r) (u : R+ε ≤ A)
    (a : Hit c n i (R*r) g v) (b : Hit c n j (A*r) F w)
    (e : (A-ε)*r < dist (critical j c) (critical n c)) : j < i :=
  ordered a b ((mul_le_mul_of_nonneg_right (by linarith only [u]) p.le).trans e.le)

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
