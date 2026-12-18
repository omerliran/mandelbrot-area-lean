module

public import MandelbrotArea.SurgeryPeakTubeLarge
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
# The reflected terminal map contracts at both its input and output scales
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

public lemma Stop.floor (h : Stop c w n i j k d B K H T η L)
    (s : c ∉ attracting) (z : 1 ≤ K) (l : m ≤ n) :
    d ≤ (K*scaleCost)*‖critical m c‖^2 := by
  obtain ⟨y,⟨q,t,g⟩,x⟩ := Span.first_root s m
  rw [mul_assoc]
  exact (h.safe y ⟨q,t.trans l,g⟩).trans (mul_le_mul_of_nonneg_left x (zero_le_one.trans z))

public lemma Stop.expands (h : Stop c w n i j k d B K H T η L)
    (s : c ∉ attracting) (z : 1 ≤ K)
    (x : K*scaleCost*A^2 < ‖dyn c j‖^2*d) :
    A < ‖dyn c (j+1)‖ := by
  have U := mul_le_mul_of_nonneg_left (h.floor s z h.pair.step.stop.le) (sq_nonneg ‖dyn c j‖)
  have t := one_pos.trans_le (one_le_mul_of_one_le_of_one_le z Span.scale_one)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  apply lt_of_mul_lt_mul_left _ t.le
  rw [Rescaling.critical_step]
  linarith only [x,U,mul_nonneg t.le (sq_nonneg A)]

public lemma chain (c : ℂ) (p : j+1+k = n) :
    ‖dyn c n‖ = ‖deriv ((quad c)^[k]) (critical (j+1) c)‖*‖dyn c (j+1)‖ := by
  rw [← p,Nat.add_comm,dyn_add c (j+1) k,norm_mul]

public lemma Stop.contracts (h : Stop c w n i j k d B K H T η L)
    (s : c ∉ attracting) (z : 1 ≤ K)
    (x : K*scaleCost*(M*‖dyn c (n+1)‖)^2 < ‖dyn c j‖^2*d) :
    M*‖critical j c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1 ∧
    M*‖critical n c‖*‖deriv ((quad c)^[k]) (critical (j+1) c)‖ < 1 := by
  have p := norm_pos_iff.mpr (no_short_of_out s j).nonzero
  have a := h.expands s z x
  have r := chain c h.pair.index
  have D : M*‖dyn c n‖ < ‖dyn c j‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 p.le
    apply lt_of_mul_lt_mul_right _ h.pos.le
    rw [Rescaling.critical_step] at x
    linarith only [x,mul_le_mul_of_nonneg_left (h.floor s z (le_refl n))
      (sq_nonneg (M*‖dyn c n‖)),mul_nonneg (sq_nonneg (M*‖dyn c n‖)) h.pos.le]
  constructor
  · rw [r,Rescaling.critical_step] at D
    apply lt_of_mul_lt_mul_right _ p.le
    linarith only [D,p]
  have q := norm_pos_iff.mpr (no_short_of_out s (j+1)).nonzero
  rw [Rescaling.critical_step c n,r] at a
  apply lt_of_mul_lt_mul_right _ q.le
  linarith only [a,q]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
