module

public import MandelbrotArea.SurgeryShortLiftStep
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
# Geometric growth absorbs all small rim losses in a block
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

public structure Rule (c y : ℂ) (n m : ℕ) (A L : ℝ) : Prop where
  clear : ∀ k < m, 4*L < A*‖critical k c‖^2
  floor : ∀ i < n, dist (critical i c) y < L → 4*A ≤ ‖dyn c i‖
  growth : ∀ i j, i < j → j < n → j < i+m →
    dist (critical i c) y < L → dist (critical j c) y < L → 2*‖dyn c i‖ ≤ ‖dyn c j‖

public theorem block (p : 0 < ε) (u : ε ≤ 1/8)
    (X : Rule c y n m A L) (v : 0 < R) (t : R ≤ L)
    (d : k ≤ n) (j : i ≤ k) (w : k ≤ i+m) (G : Along c y z n i r)
    (o : R/2 ≤ r) (a : r ≤ R)
    (B : ∀ b, i ≤ b → b < k → dist (critical b c) y < L →
      2*(A*R) ≤ (r-R/2)*‖dyn c b‖) :
    Stop c y z n ε L ∨ Along c y z n k (R*(ε/2)) := by
  induction j using Nat.decreasingInduction generalizing r with
  | self =>
    exact Or.inr (G.mono (by positivity)
      (le_trans (by linarith only [v,mul_le_mul_of_nonneg_left u v.le] : R*(ε/2) ≤ R/2) o))
  | of_succ i h ih =>
    have g : 0 < r := (half_pos v).trans_le o
    have y' : ∀ l < m, 4*r^2 < A*R*‖critical l c‖^2 := by
      intro l q
      linarith only [mul_lt_mul_of_pos_right (X.clear l q) v,
        mul_le_mul_of_nonneg_right t v.le,pow_le_pow_left₀ g.le a 2]
    rcases step G h d w p u (a.trans t) y' with Z|Z|Z|⟨r',Y,V,e,U⟩
    · exact Or.inl Z
    · exact Or.inr (Z.mono (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right o p.le]))
    · exact ih (by omega) Z o a (fun _ l ↦ B _ (by omega))
    have e' := e.trans_le (a.trans t)
    have r'₀ := B i le_rfl h e'
    have H : 0 < r'-R/2 := by
      apply pos_of_mul_pos_left _ (norm_nonneg (dyn c i))
      linarith only [U,r'₀,mul_nonneg (sub_nonneg.mpr V.le) (norm_nonneg (dyn c i))]
    refine ih (by omega) Y (sub_nonneg.mp H.le) (V.le.trans a) ?_
    intro b l q x
    have z' := X.growth i b (by omega) (by omega) (by omega) e' x
    linarith only [U,r'₀,mul_le_mul_of_nonneg_left z' H.le]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
