module

public import MandelbrotArea.SurgeryResidualProductBridge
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
# The localized product test only up to the complementary length
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public theorem suffix (v : 1 ≤ C) (p : 0 < ι) (t : ι ≤ 1) (e : 0 < σ) :
    ∃ H α : ℝ, 1 ≤ H ∧ 0 < α ∧
      ∀ {c x : ℂ} {d : ℝ} {m j : ℕ}, c ∉ attracting → 0 < d →
        Bridge c x m j C ι d → (quad c)^[j+m] x = 0 →
        Allowed c (critical (j+m) c) j (σ*d*‖dyn c (j+m)‖) (H*(d*‖dyn c (j+m)‖)) →
        InjOn ((quad c)^[j+m]) (ball x (α*d)) := by
  have u := one_pos.trans_le v
  have q : ι/(4*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [t,v])
  obtain ⟨H,β,g,b,W⟩ := LocalProduct.flow v (by positivity) q e 1
  refine ⟨H,min (ι/16) (β/(2*C)),g,by positivity,?_⟩
  intro c x d m j s D F Z Y
  let M := ‖deriv ((quad c)^[j]) (critical m c)‖
  have f : (quad c)^[j] (critical m c) = critical (j+m) c := by
    rw [critical_eq,critical_eq,iterate_add_apply]
  have a : (quad c)^[m] x ≠ critical m c := by
    intro h
    apply LocalSize.no_zero s (j+m)
    rw [← f,← h,← iterate_add_apply,Z]
  have w : ‖dyn c (j+m)‖ = M*‖dyn c m‖ := by rw [dyn_add,norm_mul]
  have r := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have l : 0 < M := pos_of_mul_pos_left
    ((norm_pos_iff.mpr (no_short_of_out s (j+m)).nonzero).trans_eq w) r.le
  have h : Allowed c ((quad c)^[j] (critical m c)) j (σ*(d*‖dyn c m‖)*M)
      (H*(d*‖dyn c m‖*M)) := by
    rw [w] at Y
    rw [f,show σ*(d*‖dyn c m‖)*M = σ*d*(M*‖dyn c m‖) by ring,
      show d*‖dyn c m‖*M = d*(M*‖dyn c m‖) by ring]
    exact Y
  have V := W s l (mul_pos D r) h le_rfl (by rw [one_mul]) a F.path
  have T : ‖deriv ((quad c)^[m]) c‖ = ‖dyn c m‖ := by rw [(state _ _ _).2.deriv];rfl
  rw [← T] at r V
  rw [iterate_add]
  exact F.endpoint.combine (iterate_entire c m) p D u r V

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
