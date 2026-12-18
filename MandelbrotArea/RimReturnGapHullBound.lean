module

public import MandelbrotArea.RimReturnGapHullFrame
public import MandelbrotArea.BackwardLanding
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
# Derivative bounds for all preimages enclosed by a phase circuit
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
namespace PhaseHull
open Rescaling Rescaling.Span Rescaling.Growth Preimages PhaseTube Envelope
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem bounded (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c y : ℂ} {n j : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      Frame c n r T η S → y ∈ solid S → j ≤ n → (quad c)^[j] y = 0 →
      r * ‖mulAt c y j‖ ≤ C ∧ ‖critical j c‖ ≤ C*r ∧ ‖(quad c)^[n-j] 0‖ ≤ C*r := by
  obtain ⟨L,p,H⟩ := carry b t q u 1
  obtain ⟨K,e,E⟩ := carry b t q u (12*L)
  let C := max L (max K (K/η))
  have l : L ≤ C := le_max_left _ _
  have w : max K (K/η) ≤ C := le_max_right _ _
  refine ⟨C,p.trans_le l,?_⟩
  intro c y n j r S s h f g V a z
  have r₀ : 0 < r := f.symm ▸ norm_pos_iff.mpr (LocalSize.no_zero s n)
  have G (x) (m : x ∈ S) : ‖(quad c)^[n] x‖ ≤ L*r :=
    H s h f g g.base m le_rfl (by rw [← critical_eq,one_mul,f])
  obtain ⟨v,o,R⟩ := height s (mul_pos p r₀) a V z G
  have I (x) (m : x ∈ S) : ‖(quad c)^[j] x‖ ≤ K*r :=
    E s h f g o m a (by rw [mul_assoc];exact R)
  have M := derivative_bound V z I (show 0 < η*r^2 by positivity) (mul_pos e r₀)
    (fun _ m ↦ (g.clean m).2 _ ⟨j,Nat.lt_succ_of_le a,z⟩)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ ((le_max_right _ _).trans w)
    exact (mul_le_mul_of_nonneg_left M r₀.le).trans_eq (by field_simp)
  · rw [critical_eq]
    exact (I c g.base).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans w) r₀.le)
  rw [← z,← iterate_add_apply,Nat.sub_add_cancel a]
  exact (V _ (fun _ ↦ (state c _ n).2.differentiableAt) _ (mul_pos p r₀).le G).trans
    (mul_le_mul_of_nonneg_right l r₀.le)

public theorem lifted (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) (p : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c z : ℂ} {n j : ℕ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → Frame c n ‖critical n c‖ T η S →
      quad c z ∈ solid S → j ≤ n → (quad c)^[j+1] z = 0 →
      ‖z‖ ≤ A*‖critical n c‖ → ‖mulAt c z (j+1)‖ ≤ K := by
  obtain ⟨C,e,H⟩ := bounded b t q u
  refine ⟨2*A*C,by positivity,?_⟩
  intro c z n j S s h g V a l X
  rw [iterate_succ_apply] at l
  rw [Backward.step,norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_right X (norm_nonneg (mulAt c (quad c z) j)),
    mul_le_mul_of_nonneg_left (H s h rfl g V a l).1 p.le]

end PhaseHull
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
