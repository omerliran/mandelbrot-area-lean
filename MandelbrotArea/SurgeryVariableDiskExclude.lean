module

public import MandelbrotArea.SurgeryVariableDiskObstacle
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
# Uniform exclusion of near identity maps at a common target radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Cascade
open Gap.RigidReturn.Sweep

/-- Every iterate through depth q stays separated from the identity on each disk
at this scale, irrespective of the lower bound of its derivatives. -/
public theorem no_disk (t : 0 < T) (g : 0 < γ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {q : ℕ} {L : ℝ}, 0 < L → Wide c q (L^2) →
      0 < q → dist x c ≤ T*L^2 → ¬ Extension.Disk c x q L γ θ := by
  let α := min γ ((1/1024)/32768)
  have a : 0 < α := by unfold α; positivity
  have b : 32768*α ≤ 1/1024 := by
    linarith only [show α ≤ (1/1024)/32768 from min_le_right _ _]
  obtain ⟨m,B⟩ := Span.Circuit.reach (2*T/α)
  obtain ⟨θ,p,_,W⟩ := WideFlat.around (by norm_num : (0:ℝ)<1/1024) (by norm_num) a b m
    (by norm_num : (0:ℝ)<1)
  refine ⟨θ,p,?_⟩
  intro c x q L o h l X D
  have G := sq_pos_of_pos o
  have V : Span.Circuit.linked (closedBall c (T*L^2)) (α*L^2) x m c := by
    apply B (convex_closedBall _ _).isPreconnected (mem_closedBall.mpr X)
      (mem_closedBall_self (by positivity)) (by positivity)
    intro y e
    rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
    linarith only [mem_closedBall.mp e,X,dist_triangle_right y x c]
  have Y := (W o (fun z _ ↦ one h o z) V (D.mono le_rfl (min_le_left _ _))).center a
  rw [← critical_eq,← Nat.sub_add_cancel l,square_distance] at Y
  have R := h 0 (q-1) (by omega)
  rw [show dyn c 0 = 1 from rfl,norm_one,mul_one] at R
  linarith only [R,Y,G]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
