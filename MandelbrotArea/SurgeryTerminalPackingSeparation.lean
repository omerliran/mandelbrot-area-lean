module

public import MandelbrotArea.SurgeryMassClockPressure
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
# Earlier orbit spacings from a terminal injective disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk

/-- An isolated terminal image under a univalent iterate separates all
earlier orbit positions, with distance proportional to the later derivative. -/
public theorem separate (e : 0 < r)
    (u : InjOn ((quad c)^[q]) (ball c r))
    (v : ∀ i, 0 < i → i < q → r*‖dyn c q‖ ≤ dist (critical i c) (critical q c))
    (p : 0 < i) (l : i < j) (k : j ≤ q) :
    r*‖dyn c j‖/64 ≤ dist (critical i c) (critical j c) := by
  by_contra! b
  have W : InjOn ((quad c)^[j]) (ball c (r/16)) := by
    intro x a y h f
    have D := ball_subset_ball (x:=c) (by linarith only [e] : r/16 ≤ r)
    apply u (D a) (D h)
    rw [← Nat.sub_add_cancel k,iterate_add]
    exact congrArg ((quad c)^[q-j]) f
  have T : critical i c ∈ ball ((quad c)^[j] c) (r/16*‖deriv ((quad c)^[j]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c j).2.deriv]
    change _ < r/16*‖dyn c j‖/4
    linarith only [b]
  obtain ⟨z,h,g⟩ := koebe_quarter' ((iterate_entire c j).mono (subset_univ _)) W T
  have d := mem_ball.mp h
  have Y := (physical_growth ((iterate_entire c q).mono (subset_univ _))
    u (z:=z) (by linarith only [d,e])).1
  have G : (quad c)^[q] z = critical (q-j+i) c := by
    rw [← Nat.sub_add_cancel k,iterate_add_apply,g,critical_eq,←iterate_add_apply,← critical_eq]
    congr 1
    omega
  rw [G,(state c c q).2.deriv,← critical_eq] at Y
  change _ ≤ 2*dist z c*‖dyn c q‖ at Y
  have D : 0 < ‖dyn c q‖ := by
    have X := u.deriv_ne_zero isOpen_ball (mem_ball_self e) (iterate_entire c q c (mem_univ _))
    rw [(state _ _ _).2.deriv] at X
    exact norm_pos_iff.mpr X
  linarith only [Y,v (q-j+i) (by omega) (by omega),mul_lt_mul_of_pos_right d D,mul_pos e D]

public lemma last (h : Contacts.Deep c n 2)
    (a : r*‖dyn c (n+1)‖ ≤ ‖critical n c‖^2) (i : ℕ) (b : 0 < i) (l : i < n+1) :
    r*‖dyn c (n+1)‖ ≤ dist (critical i c) (critical (n+1) c) := by
  have u := dist_triangle (critical i c) (critical (n+1) c) c
  rw [← Nat.sub_add_cancel b,square_distance,square_distance,Nat.sub_add_cancel b] at u
  have f := pow_le_pow_left₀ (by positivity) (h (i-1) (by omega)) 2
  linarith only [u,f,a,sq_nonneg ‖critical n c‖]

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
