module

public import MandelbrotArea.SurgeryHalfProductEligible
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
# A residual obstruction after each eligible prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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
open ProductPath

@[expose] public def fee (T K B : ℝ) := B+cost T K^2

public lemma fee_base (T K : ℝ) (b : 1 ≤ B) : 1 ≤ fee T K B :=
  b.trans (le_add_of_nonneg_right (sq_nonneg _))

public theorem force (J : ℝ) (k : 1 ≤ K) (w : 2 ≤ H) (a : 0 < A) :
    ∃ T B C M : ℝ, 1 ≤ T ∧ 1 ≤ B ∧ 1 ≤ C ∧ 0 < M ∧
      ∀ {c : ℂ} {n : ℕ} {R r D : ℝ}, c ∉ attracting → 0 < r →
        Punctures.Core c R r D J → Schottky.clear c R n → MarkedPair c n K M R r →
        ∃ d : ℝ, 0 < d ∧ ResidualProduct.Budget c n K d ∧ ∀ m ≤ n,
          Eligible c m d K H T B → ¬ Gate c m n d (1/(fee T K B*A*K)) C := by
  obtain ⟨L,η,l,e,v,g⟩ := Growth.contact_path J
  obtain ⟨T,B,ι,ε,t,x,p,r,o,S⟩ := station L k e v w
  have U := one_pos.trans_le (fee_base T K x)
  have y := one_pos.trans_le k
  have q : 0 < 1/(fee T K B*A*K) := by positivity
  obtain ⟨C,α,δ,b,h,_,u,V⟩ := ProductPath.advance L p o r v q
  refine ⟨T,B,C,1/α,t,x,b,by positivity,?_⟩
  rintro c n R r D s y j f ⟨b₀,T₀,x,z,U,h₀,b',W,X,Y,_,Z,b,F⟩
  have i := W x ⟨n,le_rfl,X⟩
  have q := h₀.trans_le i
  have J : ResidualProduct.Budget c n K (dist x c) := fun y d ↦
    Y.trans (mul_le_mul_of_nonneg_left (W y d) (zero_le_one.trans k))
  refine ⟨_,q,J,?_⟩
  intro m l A P
  have a' := dist_pos.mp q
  have H := g y j f U a' δ u
  have e := H.reverse.end_mem (Ne.symm a')
  have J' := S s q e J l A
  have R' : Station c n n L η (dist x c) α δ := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' l
    exact V s le_rfl q e J' P
  apply b
  apply R' _ H _ (mem_ball_self (mul_pos h q)) (Z.trans X.symm)
  rw [mem_ball]
  have G : 1/α * dist z x < dist x c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) b') dist_nonneg) (F.trans_le i)
  rwa [one_div,inv_mul_lt_iff₀ h] at G

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
