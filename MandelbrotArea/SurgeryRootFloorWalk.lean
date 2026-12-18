module

public import MandelbrotArea.SurgeryRootFloorStep
public import MandelbrotArea.ChainDerivative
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
# Uniform derivative comparison by a chain of local univalence disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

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
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open LastDisk

public theorem transfer (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ}, 0 < r → dist x c ≤ r^2 →
      (∀ z, dist z c ≤ r^2 → InjOn ((quad c)^[n]) (ball z (r^2/(16*B)))) →
      ‖dyn c n‖ ≤ A*‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (256*B) (by norm_num : (1:ℝ) < 2)
  refine ⟨(2:ℝ)^(2^i:ℕ),one_le_pow₀ (by norm_num),?_⟩
  intro c x n r p v G
  let d := r^2/(16*B)
  have a := one_pos.trans_le b
  have D : 0 < d := by unfold d;positivity
  have W : Walk (fun q ↦ dist c q + dist q x ≤ dist c x) (d/16) c x (2^i) := by
    apply Walk.segment _ (fun _ e ↦ e)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.le (by positivity))
    unfold d
    field_simp
    rw [dist_comm]
    linarith only [v]
  rw [← show ‖deriv ((quad c)^[n]) c‖ = ‖dyn c n‖ by rw [(state c c n).2.deriv];rfl]
  apply W.ratio (f:=deriv ((quad c)^[n]))
  intro z _ y Y e
  have t : dist y c ≤ r^2 := by
    rw [dist_comm]
    rw [dist_comm x] at v
    linarith only [v,Y,dist_nonneg (x:=y) (y:=x)]
  exact (physical_growth ((iterate_entire c n).mono (subset_univ _)) (G y t)
    (z:=z) (by linarith only [e,D])).2

end RootFloor

end
end MandelbrotArea.Periods.Surgery
