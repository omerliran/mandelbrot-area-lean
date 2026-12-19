module

public import MandelbrotArea.SurgeryMassClockBound
public import MandelbrotArea.QuadHighEnergy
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
# A single spatial improvement enforces depth and bounds high moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassClock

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

public theorem Bound.high (h : Bound c n B ξ) (s : c ∉ attracting)
    (d : Contacts.Deep c n 1) (e : 0 < B) (v : 0 ≤ ξ) (w : ξ < (N:ℝ)) :
    High.energy c n N ≤ 2*B*Real.exp ξ/(1-Real.exp (-((N:ℝ)-ξ))) := by
  refine le_trans (le_of_eq ?_) (h.moment s d e v w)
  unfold High.energy
  apply Finset.sum_congr rfl
  intro i _
  rw [High.atom,Prefix.stretch,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log
    (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i)) (norm_pos_iff.mpr (LocalSize.no_zero s n))),
    ← inv_pow,inv_div,div_eq_mul_inv]

public lemma Bound.le (h : Bound c n B ξ) (t : B ≤ C) : Bound c n C ξ := by
  intro i l x v f
  exact (h i l x v f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le) (weights_pos c _).le)

public lemma Bound.univalent (h : Bound c n B ξ) (a : 0 ≤ t)
    (b : B*Real.exp (ξ*t) < 1) :
    InjOn ((quad c)^[n]) (ball c (256*(Real.exp t*‖critical n c‖)^2)) := by
  cases n with
  | zero => exact injOn_id _
  | succ n =>
    by_contra F
    have y := h n (Nat.lt_succ_self n) t a F
    exact ((weights_mono c (Nat.le_succ n)).trans y).not_gt
      (mul_lt_of_lt_one_left (weights_pos c n) b)

public lemma Bound.deep (h : Bound c n B ξ) (s : c ∉ attracting)
    (l : 1 ≤ L) (b : B*Real.exp (ξ*Real.log L) < 1) : Contacts.Deep c n L := by
  have y := h.univalent (Real.log_nonneg l) b
  have o := one_pos.trans_le l
  rw [Real.exp_log o] at y
  intro i a
  by_contra! w
  obtain ⟨m,g,H⟩ := initial s (mul_pos o (norm_pos_iff.mpr (LocalSize.no_zero s n))) w.le
  apply H.fold
  intro x u z t j
  apply y u t
  rw [← Nat.sub_add_cancel (show m+1 ≤ n by omega),iterate_add]
  exact congrArg ((quad c)^[n-(m+1)]) j

public theorem Bound.small (h : Bound c n (1/(2*Real.exp (ξ*Real.log L))) ξ)
    (s : c ∉ attracting) (l : 1 ≤ L) (v : 0 ≤ ξ) :
    Contacts.Deep c n L ∧ Bound c n 1 ξ := by
  have a := Real.one_le_exp_iff.mpr (mul_nonneg v (Real.log_nonneg l))
  refine ⟨h.deep s l ?_,h.le ((div_le_one (by positivity)).mpr (by linarith only [a]))⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [a]

end MassClock

end
end MandelbrotArea.Periods.Surgery
