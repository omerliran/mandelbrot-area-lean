module

public import MandelbrotArea.SurgeryProductPathReach
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Fixed gains force failure of every short chain of tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct

public theorem force (H : ℝ) (k : 1 ≤ K) (t : 0 < σ) (q₀ : ℕ) :
    ∃ T M : ℝ, 1 ≤ T ∧ 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {R r D : ℝ},
      c ∉ attracting → 0 < r → Punctures.Core c R r D H → Schottky.clear c R n →
      MarkedPair c n K M R r →
      ∃ d : ℝ, 0 < d ∧ ResidualProduct.Budget c n K d ∧ ¬ Reach c d σ T q₀ n := by
  obtain ⟨B,η,l,e,v,g⟩ := Growth.contact_path H
  obtain ⟨T,α,ε,u,o,_,p,h⟩ := transport B e v t q₀
  refine ⟨T,1/α,u,by positivity,?_⟩
  rintro c n R r D s y j f ⟨b₀,T₀,x,z,U,h₀,b',W,X,Y,_,Z,b,F⟩
  have i := W x ⟨n,le_rfl,X⟩
  have q := h₀.trans_le i
  have J : ResidualProduct.Budget c n K (dist x c) := fun y d ↦
    Y.trans (mul_le_mul_of_nonneg_left (W y d) (zero_le_one.trans k))
  refine ⟨_,q,J,?_⟩
  intro b₁
  have a' := dist_pos.mp q
  have H := g y j f U a' ε p
  have S := h s le_rfl q (H.reverse.end_mem (Ne.symm a')) b₁ x H
  apply b
  apply S _ (mem_ball_self (mul_pos o q)) (Z.trans X.symm)
  rw [mem_ball]
  have G : 1/α * dist z x < dist x c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) b') dist_nonneg) (F.trans_le i)
  rwa [one_div,inv_mul_lt_iff₀ o] at G

end ProductPath

end
end MandelbrotArea.Periods.Surgery
