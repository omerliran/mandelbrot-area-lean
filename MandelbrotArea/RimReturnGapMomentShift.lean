module

public import MandelbrotArea.RimReturnGapVisitSlope
public import MandelbrotArea.RescaleSignedChain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# Normalized displacements on an arbitrary terminal interval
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def offset (c : ℂ) (i j : ℕ) (z : ℂ) :=
  ((quad c)^[j-i] z - critical j c) / dyn c j

@[expose] public def tail (c : ℂ) (j n : ℕ) :=
  signedMoment c 1 n - signedMoment c 1 j

@[expose] public def squares (c : ℂ) (j n : ℕ) :=
  Signed.energy c n - Signed.energy c j

public lemma offset_step (s : c ∉ attracting) (l : i ≤ j) (z : ℂ) :
    offset c i (j+1) z = offset c i j z * (1+weightAt c j * offset c i j z) := by
  have y := LocalSize.no_zero s j
  have k := Signed.regular s j
  rw [offset,offset,Nat.succ_sub l,iterate_succ_apply',dyn_succ,weightAt,
    show critical (j+1) c = quad c (critical j c) from rfl]
  unfold quad
  field_simp
  ring

public lemma base (l : i ≤ j) : offset c i j (critical i c) = 0 := by
  rw [offset,critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq,sub_self,zero_div]

public lemma initial (s : c ∉ attracting) (i : ℕ) :
    offset c (i+1) (i+1) c * (-4*weightAt c i) = 1 := by
  have y := LocalSize.no_zero s i
  have k := Signed.regular s i
  rw [offset,Nat.sub_self,iterate_zero_apply,dyn_succ,weightAt,
    show critical (i+1) c = quad c (critical i c) from rfl]
  unfold quad
  field_simp
  ring

public lemma continuous (c : ℂ) (i j : ℕ) : Continuous (offset c i j) :=
  ((iterate_entire c _).continuous.sub continuous_const).div_const _

public lemma tail_step (c : ℂ) (j n : ℕ) : tail c j n = weightAt c j + tail c (j+1) n := by
  rw [tail,tail,Signed.moment_step]
  ring

public lemma squares_step (c : ℂ) (j n : ℕ) :
    squares c j n = ‖weightAt c j‖^2 + squares c (j+1) n := by
  rw [squares,squares,Signed.energy_step];ring

public lemma positive (c : ℂ) (l : i ≤ j) : 0 ≤ squares c i j :=
  sub_nonneg.mpr (Signed.energy_le c l)

public lemma less (c : ℂ) (n : ℕ) (l : i ≤ j) : squares c j n ≤ squares c i n :=
  sub_le_sub_left (Signed.energy_le c l) _

public lemma component (c : ℂ) (l : i ≤ j) (p : j < n) :
    ‖weightAt c j‖^2 ≤ squares c i n := by
  apply le_trans _ (less c n l)
  rw [squares_step]
  exact le_add_of_nonneg_right (positive c p)

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
