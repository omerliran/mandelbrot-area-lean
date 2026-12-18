module

public import MandelbrotArea.SurgeryOptimalProductInverse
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
# Protection against all earlier roots for one shortened pair
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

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

public theorem obstruction (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {D : ℝ}, c ∈ exceptional → ¬Ample c → 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2*(i+j)+1 < n ∧ Short c n i j A H C ∧ Best c n i j (C*A) := by
  have R := Span.scale_one.trans a
  obtain ⟨C,t,G⟩ := HalfProduct.obstruction p (by linarith only [a,R] : Span.scaleCost ≤ 2*A) w
  have U := one_pos.trans_le t
  have o := one_pos.trans_le R
  refine ⟨2*C,by linarith only [t],?_⟩
  intro c D s u b
  filter_upwards [G s u b] with n F
  intro x z
  obtain ⟨k,l,r,I⟩ := F x z
  obtain ⟨i,j,q,W,S⟩ := pick c n k l (2*C*A)
  have Y (y) (m : y ∈ zeros c n) : score c n (2*C*A) i j < 2*C*(dist y c*‖dyn c n‖) := by
    apply lt_of_le_of_lt S
    unfold score amount
    linarith only [I.witness.2.1 _ m,mul_lt_mul_of_pos_left (I.witness.2.2 _ m) U]
  refine ⟨i,j,by omega,⟨⟨by omega,?_,?_⟩,by omega,?_⟩,W⟩
  · intro y m
    have B := Y y m
    unfold score at B
    linarith only [B,mul_pos (show 0 < 2*C*A by positivity) (positive s.2 i j)]
  · intro y m
    have B := Y y m
    unfold score amount at B
    apply lt_of_mul_lt_mul_left _ U.le
    linarith only [B,dist_nonneg (x:=critical i c) (y:=critical n c)]
  intro m h e
  have J : NearRecord c n m H C := by
    intro k l f
    exact e _ l (fun _ b ↦ (f _ b).trans (mul_le_mul_of_nonneg_right
      (by linarith only [t] : C ≤ 2*C) (by positivity)))
  have := I.after m h J
  omega

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
