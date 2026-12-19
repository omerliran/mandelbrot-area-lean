module

public import MandelbrotArea.SurgeryTerminalPackingSeparation
public import MandelbrotArea.RimReturnTimingEnergy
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
# Quantitative spacings before every isolated critical return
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

/-- No time, derivative or low record hypothesis. -/
public theorem distance (s : c ∉ attracting) (e : 0 < L) (u : Contacts.Deep c n (L+1))
    (l : i < j) (k : j < n) :
    L*‖critical n c‖^2*‖dyn c (j+1)‖ ≤
      128*‖dyn c (n+1)‖*dist (critical (i+1) c) (critical (j+1) c) := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have d := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have V (m : ℕ) (b : m < n) : L*‖critical n c‖ ≤ dist (critical m c) (critical n c) := by
    rw [dist_eq_norm]
    linarith only [u m b,norm_sub_norm_le (critical m c) (critical n c)]
  have h : Backward.Inverse c (critical n c) c n (L*‖critical n c‖) :=
    land (mul_pos e p) (critical_eq _ _).symm V
  let r := L*‖critical n c‖/(4*‖dyn c n‖)
  have o : 0 < r := by unfold r; positivity
  have a : 4*r*‖dyn c n‖ = L*‖critical n c‖ := by unfold r; field_simp
  have b : InjOn ((quad c)^[n]) (ball c r) := by
    apply Cascade.image_disk _ h
    rw [(state _ _ _).2.deriv]
    exact a.le
  have g := separate o b (fun m _ l ↦ by linarith only [a,V m l,mul_pos o d])
    (Nat.succ_pos i) (Nat.succ_lt_succ l) k
  rw [critical_step c n]
  linarith only [mul_le_mul_of_nonneg_left g (mul_pos p d).le,
    congrArg (fun t : ℝ ↦ ‖critical n c‖*‖dyn c (j+1)‖*t) a]

public lemma constant_distance (s : c ∉ attracting) (u : Contacts.Deep c n 2)
    (l : i < j) (k : j < n) (d : ‖dyn c (n+1)‖ ≤ B*‖dyn c (j+1)‖) :
    ‖critical n c‖^2 ≤ 128*B*dist (critical (i+1) c) (critical (j+1) c) := by
  have w := distance s (L:=1) one_pos (by norm_num; exact u) l k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s (j+1)).nonzero)
  linarith only [w,mul_le_mul_of_nonneg_right d (dist_nonneg
    (x:=critical (i+1) c) (y:=critical (j+1) c))]

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
