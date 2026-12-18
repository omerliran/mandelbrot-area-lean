module

public import MandelbrotArea.RimReturnGapLocalQuiet
import Ray.Analytic.Log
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
# The comparison disk can shrink with the terminal derivative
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- A version using only the critical orbit. -/
@[expose] public def Scaled (c : ℂ) (n : ℕ) (A K : ℝ) :=
  ∀ i ≤ n, dist (critical i c) (critical n c) ≤ K*dist (critical n c) c*‖dyn c n‖ →
    ‖dyn c n‖ ≤ A * ‖dyn c i‖

public theorem Scaled.pinned (h : Scaled c (n+1) A (C*(2*10^121)))
    (s : c ∉ attracting) (p : 0 ≤ C) :
    Pinned c (n+1) A C := by
  intro d _ j i l m
  have W : Carve.Clearance.Outside c (n+1) (1/2) := by
    intro H _ w t z
    apply s
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [t]),rfl⟩
  obtain ⟨y,⟨q,a,r⟩,D⟩ := Carve.Clearance.earlier W (by norm_num) le_rfl (Nat.lt_succ_self n)
  apply h i l
  rw [square_distance]
  apply m.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((j q a y r).trans (by linarith only [D])) p

public theorem quiet_scaled (a : 1 ≤ A) (p : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → Scaled c (n+1) A K →
        Contacts.gain c n < ε := by
  obtain ⟨C,v,h⟩ := quiet a p
  refine ⟨C*(2*10^121),by linarith only [v],?_⟩
  intro c B s m b
  filter_upwards [h s m b] with n t
  intro j q
  exact t j (q.pinned s.2 (by linarith only [v]))

public lemma scaled_drift (o : 0 ≤ K)
    (q : 2*B ≤ A) (p : dist z y ≤ K*dist y c*A) :
    Real.exp (2*K*B)*dist z c ≤ Real.exp (2*K*A)*dist y c := by
  have V : dist z c ≤ (K*A+1)*dist y c := by
    linarith only [dist_triangle z y c,p]
  have u : Real.exp (2*K*B)*(K*A+1) ≤ Real.exp (2*K*A) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K*A))
      (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left q o]
  exact (mul_le_mul_of_nonneg_left V (Real.exp_pos _).le).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right u dist_nonneg)

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
