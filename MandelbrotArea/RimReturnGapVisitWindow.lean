module

public import MandelbrotArea.RimReturnGapVisitSpace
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
# Individual derivative test and contacts of small derivative for a fixed improvement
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

@[expose] public def Single (c : ℂ) (n m : ℕ) (T K : ℝ) :=
  ∃ i j : ℕ, m*(j+1) ≤ n+1 ∧ i+1 = n-j ∧
    ‖critical i c‖ * ‖dyn c n‖ ≤ K * (‖critical n c‖ * ‖dyn c i‖) ∧
    ∃ R g v, Hit c n j R g v ∧ R ≤ T*‖critical n c‖

@[expose] public def Dense (c : ℂ) (n m : ℕ) (T d ε : ℝ) :=
  ∀ L ∈ Icc (T+d) (2*T), ∃ j : ℕ, m*(j+1) ≤ n+1 ∧ ∃ R g v,
    Hit c n j R g v ∧ (L-d)*‖critical n c‖ < dist (critical j c) (critical n c) ∧
    R ≤ L*‖critical n c‖ ∧ ‖critical n c‖*‖dyn c j‖ < ε

public theorem window (b : 1 ≤ B) (p : 0 < δ) (m : ℕ) (v : 0 < k) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ d ε : ℝ, 0 < d → 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ᶠ n in atTop,
        Shielded c n B → (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        Single c n m (2*T) K ∨ Dense c n m T d ε := by
  obtain ⟨C,a,H⟩ := Subperiod.witness m b p v
  obtain ⟨T,t,U⟩ := weak b a
  refine ⟨T,t,?_⟩
  intro d ε o e
  obtain ⟨K,y,F⟩ := U d ε o e
  refine ⟨K,y,?_⟩
  intro c s f
  filter_upwards [H s f] with n W
  intro h z
  obtain ⟨j,l,u,x,_⟩ := W h z
  have M (i) (r : i ≤ j) : m*(i+1) ≤ n+1 :=
    (Nat.mul_le_mul_left m (by omega)).trans l
  by_cases q : Large c n j (2*T) K
  · obtain ⟨i,g,A,Z⟩ := q
    exact Or.inl ⟨i,g,M g A,Z⟩
  right
  intro L r
  obtain ⟨i,w,G⟩ := F s h u x q L r
  exact ⟨i,M i w,G⟩

public theorem coverage (s : c ∉ attracting) (b : 1 ≤ B) (p : 0 < δ) (m : ℕ) (v : 0 < k)
    (h : ∀ T : ℝ, 1 ≤ T → ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ K : ℝ, 0 < K →
      ∃ᶠ n in atTop, Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
        ¬Single c n m (2*T) K ∧ ¬Dense c n m T d ε) : Ample c := by
  by_contra f
  obtain ⟨T,t,U⟩ := window b p m v
  obtain ⟨d,ε,o,e,H⟩ := h T t
  obtain ⟨K,y,F⟩ := U d ε o e
  obtain ⟨_,⟨w,g,x,z⟩,a⟩ := ((H K y).and_eventually (F s f)).exists
  exact (a w g).elim x z

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
