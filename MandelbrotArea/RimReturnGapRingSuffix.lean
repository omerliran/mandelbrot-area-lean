module

public import MandelbrotArea.RimReturnGapRingBetween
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
# A wide precritical annulus forces strict one-sided return ordering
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Suffix (c : ℂ) (k i : ℕ) (T : ℝ) :=
  ∀ j > i, j < k → T*‖critical i c‖ < ‖critical j c‖

public theorem Rate.suffix (h : Rate C) (u : C ≤ B) (t : 1 ≤ T)
    (w : 512*T^2 < B) (v : scaleCost*T ≤ B) (o : A*T ≤ B)
    (s : c ∉ attracting) (g : NoShort c k)
    (e : (quad c)^[k] y = 0) (d : Tracks c y k A) (a : 1 ≤ A)
    (z : Radial c k i B) : Suffix c k i T := by
  have P : 144 ≤ B := by linarith only [w,one_le_pow₀ t (n:=2)]
  have p : 0 < B := by linarith only [P]
  have b : C*B ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right u p.le
  suffices ∀ n : ℕ, ∀ i : ℕ, k-i ≤ n → Radial c k i B → Suffix c k i T from this _ _ le_rfl z
  intro n
  induction n with
  | zero => intro i r z j l m;omega
  | succ n ih =>
    intro i r z m l j
    rcases h (l.trans j) g (by linarith only [P]) p b z with x|⟨q,M,_,E⟩
    · exact (x.cut s t v o e d a).2.2 _ l j
    have x := M.lt
    rcases lt_or_ge q m with y|y
    · have F := ih q (by omega) E _ y j
      have U := M.increase P
      rw [sqsize,sqsize,← critical_eq,← critical_eq] at U
      have G := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp U
      exact (mul_le_mul_of_nonneg_left G.le (zero_le_one.trans t)).trans_lt F
    have Q : B*sqsize c c i ≤ 512*sqsize c c m := by
      rcases y.eq_or_lt with rfl|a'
      · linarith only [M.growth,show 0 ≤ sqsize c c m by unfold sqsize; positivity]
      exact between M g l a'
    have W : 512*T^2*sqsize c c i < 512*sqsize c c m :=
      (mul_lt_mul_of_pos_right w M.scale.positive).trans_le Q
    rw [mul_assoc,sqsize,sqsize,← critical_eq,← critical_eq,← mul_pow] at W
    exact (sq_lt_sq₀ (mul_nonneg (zero_le_one.trans t) (norm_nonneg _)) (norm_nonneg _)).mp
      (lt_of_mul_lt_mul_left W (by norm_num))

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
