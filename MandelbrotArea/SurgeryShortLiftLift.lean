module

public import MandelbrotArea.SurgeryShortLiftBlock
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
# Forcing a central encounter or a large univalent inverse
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

public theorem lift (p : 0 < ε) (u : ε ≤ 1/8)
    (X : Rule c y n m A L) (v : 0 < L) (w : n ≤ q*m)
    (b : (quad c)^[n] z = y) :
    Stop c y z n ε L ∨ Backward.Inverse c y z n (L*(ε/2)^q) := by
  have aux (q : ℕ) : Stop c y z n ε L ∨ Along c y z n (min n (q*m)) (L*(ε/2)^q) := by
    induction q with
    | zero =>
      right
      rw [Nat.zero_mul,min_eq_right (Nat.zero_le _),Along,Nat.sub_zero,b,pow_zero,mul_one]
      exact Backward.trivial_inverse _ v
    | succ q ih =>
      rcases ih with h|h
      · exact Or.inl h
      let R := L*(ε/2)^q
      have t : 0 < R := by unfold R; positivity
      have a : R ≤ L := mul_le_of_le_one_right v.le (pow_le_one₀
        (half_pos p).le (by linarith only [u]))
      rw [pow_succ,← mul_assoc,Nat.succ_mul]
      refine block p u X t a (min_le_left _ _) (by omega) (by omega) h
        (by linarith only [t]) le_rfl ?_
      intro i l k e
      linarith only [mul_le_mul_of_nonneg_right (X.floor i (by omega) e) t.le]
  simpa only [min_eq_left w,Along,Nat.sub_self,iterate_zero_apply] using aux q

public lemma Stop.injection (e : Backward.Inverse c (critical i c) c i (R/2))
    (q : 64*dist x c*‖dyn c i‖ < R) :
    dist ((quad c)^[i] x) (critical i c) ≤ 2*dist x c*‖dyn c i‖ ∧
      ‖deriv ((quad c)^[i]) x‖ ≤ 2*‖dyn c i‖ := by
  have J : deriv ((quad c)^[i]) c = dyn c i := by rw [(state _ _ _).2.deriv];rfl
  rw [critical_eq,← J]
  apply InnerBridge.move e
  rw [J]
  linarith only [q]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
