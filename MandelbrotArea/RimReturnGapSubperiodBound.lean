module

public import MandelbrotArea.RimReturnGapHullTest
public import MandelbrotArea.RescaleFirstLoss
public import MandelbrotArea.RescalePowerWindow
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
# Selecting an earlier return with derivative bounded below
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

public theorem retained :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → (∃ i < n, ‖critical i c‖ ≤ r) →
        ∃ i < n, ‖critical i c‖ ≤ L*r ∧ ε ≤ ‖dyn c (i+1)‖ := by
  classical
  let κ : ℝ := 1/32768
  have u : 0 < κ := by unfold κ;norm_num
  have t : 32768*κ ≤ 1 := by unfold κ;norm_num
  have L := stretch_one u (by linarith only [t])
  refine ⟨stretch (1-κ),min (1/16) (κ^3/256),L,by positivity,?_⟩
  intro c n r s p h
  let j := Nat.find h
  obtain ⟨e,a⟩ := Nat.find_spec h
  rcases lt_or_ge 1 (16*‖dyn c (j+1)‖) with k|k
  · exact ⟨j,e,a.trans (le_mul_of_one_le_left p.le L),
      (min_le_left _ _).trans (by linarith only [k])⟩
  have Z : NoShort c (j+1) := fun _ _ g ↦ s (mem_iUnion.mpr ⟨_,g⟩)
  have W : Protected c j r := by
    intro l b v
    exact False.elim (Nat.find_min h b ⟨b.trans e,v⟩)
  obtain ⟨i,_,m,d,x,Y,H,_⟩ := protected_at Z p a k W u t
  have F : x ≤ r := le_of_sq_le_sq (Y.trans
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [u,t]))) p.le
  exact ⟨m,d.trans e,H.size.trans (mul_le_mul_of_nonneg_left F (zero_le_one.trans L)),
    (min_le_right _ _).trans ((div_le_iff₀' (by norm_num : (0:ℝ)<256)).mpr H.lower)⟩

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
