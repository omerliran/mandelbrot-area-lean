module

public import MandelbrotArea.SurgeryResidualProductPrefix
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
# A single marked pair forces obstructions past every tested prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public theorem force (H : ℝ) (k : 1 ≤ K) (a : 0 < A) (t : 0 < σ) :
    ∃ T C M : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {R r D : ℝ},
      c ∉ attracting → 0 < r → Punctures.Core c R r D H → Schottky.clear c R n →
      MarkedPair c n K M R r →
      ∃ d : ℝ, 0 < d ∧ Budget c n K d ∧
        ∀ m ≤ n, Record c m d A T →
          ¬ Allowed c (critical n c) (n-m) (σ*d*‖dyn c n‖) (C*(d*‖dyn c n‖)) := by
  obtain ⟨B,η,l,e,v,g⟩ := Growth.contact_path H
  obtain ⟨T,C,α,u,w,o,h⟩ := through k (by linarith only [l] : 1 ≤ B) e v a t
  refine ⟨T,C,1/α,u,w,by positivity,?_⟩
  rintro c n R r D s y j f ⟨b₀,T₀,x,z,U,h₀,b',W,X,Y,_,Z,b,F⟩
  have i := W x ⟨n,le_rfl,X⟩
  have q := h₀.trans_le i
  have J : Budget c n K (dist x c) := fun y d ↦
    Y.trans (mul_le_mul_of_nonneg_left (W y d) (zero_le_one.trans k))
  refine ⟨_,q,J,?_⟩
  intro m r R₀ L
  have a' := dist_pos.mp q
  have H := g y j f U a'
  have S : InjOn ((quad c)^[n]) (ball x (α*dist x c)) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' r
    rw [Nat.add_sub_cancel_right] at L
    exact h s q a' J R₀ H X L
  apply b
  apply S _ (mem_ball_self (mul_pos o q)) (Z.trans X.symm)
  rw [mem_ball]
  have G : 1/α * dist z x < dist x c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) b') dist_nonneg) (F.trans_le i)
  rwa [one_div,inv_mul_lt_iff₀ o] at G

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
