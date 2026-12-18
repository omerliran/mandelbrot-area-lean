module

public import MandelbrotArea.SurgeryPeakTubeSeparate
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
# An actual short inverse contact at every outer radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public lemma branch (h : Backward.Inverse c y z k R)
    (x : 4*r*‖deriv ((quad c)^[k]) z‖ ≤ R) :
    InjOn ((quad c)^[k]) (ball z r) := by
  obtain ⟨g,F,V⟩ := h
  have J := F.slope Charts.center_mem
  rw [V] at J
  rw [(state c z k).2.deriv] at x
  change 4*r*‖mulAt c z k‖ ≤ R at x
  have p : 0 < ‖mulAt c z k‖ :=
    pos_of_mul_pos_left (J.symm ▸ F.pos) (norm_nonneg _)
  have W : ball z r ⊆ g '' Renorm.disk := by
    apply Subset.trans _ (koebe_quarter F.ana F.inj)
    rw [V]
    apply ball_subset_ball
    apply le_of_mul_le_mul_left _ p
    linarith only [x,J]
  refine InjOn.mono W ?_
  rintro _ ⟨u,U,rfl⟩ _ ⟨v,Y,rfl⟩ e
  rw [F.solves _ U,F.solves _ Y,add_right_inj] at e
  exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr F.pos.ne') e)

public theorem hit (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (p : 4096*‖critical j c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1)
    (t : 4096*‖critical n c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1)
    (a : 128*‖critical j c‖^2*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ ≤ R)
    (q : 0 < R) :
    ∃ m < k, ∃ g v, Gap.ContactsAtScale.Hit c n m R g v := by
  have b := h.index
  apply Gap.ContactsAtScale.first q (by omega : k ≤ n)
  rw [show n-k=j+1 by omega]
  intro F
  apply blocked s h p t
  apply branch F
  linarith only [a,mul_le_mul_of_nonneg_right (smaller s h p t)
    (norm_nonneg (deriv ((quad c)^[k]) (critical (j+1) c)))]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
