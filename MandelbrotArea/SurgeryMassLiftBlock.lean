module

public import MandelbrotArea.SurgeryMassLiftCost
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
# A block of lifts with summable rim losses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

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
open ShortLift

public lemma Paid.room (X : Paid c y n m A L) (v : 0 < R)
    (j : i ≤ n) (h : R ≤ r + A*R*spend c y L i) : R/2 ≤ r := by
  have g := mul_le_mul_of_nonneg_left (mono (c:=c) (y:=y) (T:=L) j) (mul_pos X.pos v).le
  linarith only [h,g,mul_le_mul_of_nonneg_right X.total v.le,v]

public theorem Paid.block (X : Paid c y n m A L)
    (s : c ∉ attracting) (p : 0 < ε) (u : ε ≤ 1/8)
    (v : 0 < R) (t : R ≤ L) (d : k ≤ n) (j : i ≤ k) (w : k ≤ i+m)
    (G : ShortLift.Along c y z n i r) (a : r ≤ R) (B : R ≤ r + A*R*spend c y L i) :
    Stop c y z n ε L ∨ ShortLift.Along c y z n k (R*(ε/2)) := by
  induction j using Nat.decreasingInduction generalizing r with
  | self =>
    exact Or.inr (G.mono (by positivity) (le_trans
      (by linarith only [v,mul_le_mul_of_nonneg_left u v.le] : R*(ε/2) ≤ R/2)
      (X.room v d B)))
  | of_succ i h ih =>
    have o := X.room v (by omega) B
    have g : 0 < r := (half_pos v).trans_le o
    have y' : ∀ l < m, 4*r^2 < A*R*‖critical l c‖^2 := by
      intro l q
      linarith only [mul_lt_mul_of_pos_right (X.clear l q) v,
        mul_le_mul_of_nonneg_right t v.le,pow_le_pow_left₀ g.le a 2]
    rcases ShortLift.step G h d w p u (a.trans t) y' with Z|Z|Z|⟨r',Y,V,e,U⟩
    · exact Or.inl Z
    · exact Or.inr (Z.mono (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right o p.le]))
    · exact ih (by omega) Z a
        (B.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mono (Nat.le_succ _)) (mul_pos X.pos v).le)))
    have e' := e.le.trans (a.trans t)
    have U' := (lt_div_iff₀ (norm_pos_iff.mpr (no_short_of_out s i).nonzero)).mpr U
    rw [div_eq_mul_inv] at U'
    refine ih (by omega) Y (V.le.trans a) ?_
    rw [add,charge,ite_eq_left e']
    linarith only [U',B]

end MassLift

end
end MandelbrotArea.Periods.Surgery
