module

public import MandelbrotArea.RimReturnGapSubperiodProduct
import Mathlib.Analysis.Complex.Schwarz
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
# Fixed multiples of an exponentially small shielded return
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
namespace Subperiod
open Rescaling Rescaling.Span Rescaling.VisitsAtScale PhaseTube
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem exponential (s : c ∈ exceptional) (f : ¬Ample c)
    (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) (t : 1 < T) (A : ℝ) :
    ∀ᶠ n in atTop, Shielded c n B → T^n*‖critical n c‖ ≤ A →
      proximity c (n-1) < (1+δ)*proximity c (k*(n+1)-1) := by
  obtain ⟨m,e⟩ := pow_unbounded_of_one_lt (4:ℝ) t
  have p : 0 < m := Nat.pos_iff_ne_zero.mpr (by intro x;rw [x,pow_zero] at e;norm_num at e)
  have X := one_pos.trans t
  obtain ⟨C,b,H⟩ := window (2*m) u d v
  have o := one_pos.trans_le b
  filter_upwards [H s.2 f,(tendsto_pow_atTop_atTop_of_one_lt t).eventually_gt_atTop
    (C^2*A^2)] with n J L
  intro h g
  apply J h
  intro j _ w
  right
  have m₀ : 2*m*j ≤ n := by rw [mul_add,mul_one] at w;omega
  have F := (Dirichlet.estimates s.1 j).1
  have P : ‖dyn c j‖^2 ≤ T^n := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) F 2)
    apply le_trans _ (pow_le_pow_right₀ t.le m₀)
    rw [show 2*m*j = m*(j*2) by ring,pow_mul,← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) e.le _
  have R := pow_le_pow_left₀ (by positivity) g 2
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 1)
  rw [one_pow,mul_pow,mul_pow]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ T^n)
  linarith only [mul_le_mul_of_nonneg_left P (show 0 ≤ C^2*‖critical n c‖^2*T^n by positivity),
    mul_le_mul_of_nonneg_left R (sq_nonneg C),L]

public theorem exponential_coverage (s : c ∈ exceptional)
    (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) (t : 1 < T)
    (h : ∃ᶠ n in atTop, Shielded c n B ∧ T^n*‖critical n c‖ ≤ A ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) : Ample c := by
  by_contra f
  obtain ⟨n,⟨b,e,g⟩,F⟩ := (h.and_eventually (exponential s f u d v t A)).exists
  exact (F b e).not_ge g

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
