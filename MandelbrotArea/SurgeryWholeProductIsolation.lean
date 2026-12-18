module

public import MandelbrotArea.SurgeryAdaptiveProductDisplacement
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
# Product control on the entire critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WholeProduct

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

@[expose] public def Test (c : ℂ) (n : ℕ) (A : ℝ) :=
  ∀ i j, i+j < n → ∃ y ∈ zeros c n,
    dist y c * ‖dyn c n‖ ≤ A*(‖critical j c‖^2*‖dyn c i‖)

public theorem isolated (H : ℝ) (k : 1 ≤ K) (a : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {R r D : ℝ},
      c ∉ attracting → Test c n A → 0 < r → Punctures.Core c R r D H →
      Schottky.clear c R n → ¬ MarkedPair c n K M R r := by
  obtain ⟨B,η,l,e,v,g⟩ := Growth.contact_path H
  have p := one_pos.trans_le k
  have d : 0 < 1/(K*A) := by positivity
  obtain ⟨_,α,_,o,h⟩ := InnerBridge.flow_product
    (by linarith only [l] : 1 ≤ B) e v d 1
  refine ⟨1/α,by positivity,?_⟩
  rintro c n R r D s w y j f ⟨u,T,x,z,U,h₀,t,W,X,Y,_,Z,b,F⟩
  have i := (W x ⟨n,le_rfl,X⟩)
  have q := h₀.trans_le i
  have L := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have E : ‖deriv ((quad c)^[n]) c‖ = ‖dyn c n‖ := by rw [(state _ _ _).2.deriv]; rfl
  have P (i m) (r : i+m < n) : 1/(K*A) * dist x c * ‖dyn c n‖ ≤
      ‖critical m c‖^2*‖dyn c i‖ := by
    obtain ⟨w,τ,ψ⟩ := w i m r
    rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity)]
    have J := Y.trans (mul_le_mul_of_nonneg_left (W w τ) p.le)
    linarith only [mul_le_mul_of_nonneg_right J L.le,mul_le_mul_of_nonneg_left ψ p.le]
  have e' := dist_pos.mp q
  have S := (h L q P E.ge (by rw [one_mul,E]) e' (g y j f U e')).2
  apply b
  apply S _ (mem_ball_self (mul_pos o q)) (Z.trans X.symm)
  rw [mem_ball]
  have J : 1/α * dist z x < dist x c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) t) dist_nonneg) (F.trans_le i)
  rwa [one_div,inv_mul_lt_iff₀ o] at J

end WholeProduct

end
end MandelbrotArea.Periods.Surgery
