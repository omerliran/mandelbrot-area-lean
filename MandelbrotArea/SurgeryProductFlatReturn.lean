module

public import MandelbrotArea.SurgeryProductFlatFlat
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
# Shortening both the product alternative and the derivative comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductFlat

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
open OptimalProduct
open ShortLift MassLift LocalCubic.Target

public theorem alternative (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {D : ℝ}, c ∈ exceptional → ¬Ample c → 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ShortLift.Short c n q A C ∨ ∃ i j, i < j ∧ j < n ∧ q*(j-i) ≤ n ∧
          ShortLift.Near c n i C ∧ ShortLift.Near c n j C ∧
          B*‖mulAt c (critical i c) (j-i)-1‖ < 1 := by
  have r : 0 < 2*price q B*A := by
    have := one_pos.trans_le b
    unfold price
    positivity
  obtain ⟨C,t,H⟩ := MassLift.necessary p r u
  refine ⟨C,t,?_⟩
  intro c D s f d
  filter_upwards [H s f d] with n G
  intro h g
  obtain ⟨z,w,e,l⟩ := nearest s.2 n
  have v := norm_pos_iff.mpr (no_short_of_out s.2 n).nonzero
  let R := dist z c * ‖dyn c n‖
  have E : 0 < R := mul_pos e v
  have NN (i) (e : dist (critical i c) (critical n c) ≤ C*R) : ShortLift.Near c n i C := by
    intro y b
    exact e.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (l y b) v.le) (zero_le_one.trans t))
  obtain ⟨k,z',o⟩ := G h g
  let m := n/q+1
  have V : n ≤ q*m := (Nat.lt_mul_div_succ n u).le
  rcases ProductFlat.pair s.2 b V E a (o _ w) with ⟨i,j,x,y⟩|⟨i,j,l',h',m',x,y,z⟩
  · exact Or.inl ⟨i,j,NN _ x,k,z',fun y' f' ↦
      y.trans_le (mul_le_mul_of_nonneg_right (l y' f') v.le)⟩
  have y' : j-i ≤ n/q := Nat.le_of_lt_succ m'
  exact Or.inr ⟨i,j,l',h',(Nat.mul_le_mul_left q y').trans (Nat.mul_div_le _ _),
    NN _ x,NN _ y,z⟩

end ProductFlat

end
end MandelbrotArea.Periods.Surgery
