module

public import MandelbrotArea.RimReturnGapSweepDeep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Derivatives and the reflected visit at a deep obstruction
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public lemma carry (a : Hit c n m R g v) (l : i+1 = n-m)
    (d : 0 < δ) (b : δ ≤ 1-‖v‖) :
    δ*‖dyn c m‖*‖dyn c (i+1)‖ ≤ 8*‖dyn c n‖ ∧
      δ^3*‖dyn c n‖ ≤ 2*‖dyn c m‖*‖dyn c (i+1)‖ := by
  have k := a.prior
  have X := Visits.chain_rule (c:=c) (show i+1 ≤ n by omega)
  rw [l,show n-(n-m) = m by omega,← l] at X
  obtain ⟨F,H⟩ := pull_carry a.chart a.inside
  rw [a.base,← l,a.reaches] at F H
  rw [X,norm_mul,← mul_assoc 8,← mul_assoc (δ^3)]
  constructor
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans F) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le b 3) (norm_nonneg _)).trans H) (norm_nonneg _)

public lemma transfer (s : c ∉ attracting) (a : Hit c n m R g v)
    (l : i+1 = n-m) (u : ‖critical n c‖ ≤ R) (d : 0 < δ) (b : δ ≤ 1-‖v‖) :
    δ^2*‖dyn c (i+1)‖ ≤ 512*R*‖dyn c n‖ ∧ δ^2*‖critical i c‖ ≤ 32*R := by
  have X := depth_floor s a u d b
  have A := (carry a l d b).1
  have U : δ^2*‖dyn c (i+1)‖ ≤ 512*R*‖dyn c n‖ := by
    linarith only [mul_le_mul_of_nonneg_right X (show 0 ≤ δ*‖dyn c (i+1)‖ by positivity),
      mul_le_mul_of_nonneg_left A a.chart.pos.le]
  refine ⟨U,?_⟩
  have J : ‖critical i c‖^2*δ^2*‖dyn c n‖ ≤ R*‖dyn c (i+1)‖ := by
    rw [Rescaling.critical_step]
    linarith only [mul_le_mul_of_nonneg_left (a.rate s l) (norm_nonneg (critical i c)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le b 2)
        (show 0 ≤ ‖critical i c‖^2*‖dyn c n‖ by positivity)]
  have p := a.chart.pos
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s n).nonzero)
  linarith only [mul_le_mul_of_nonneg_left U p.le,mul_le_mul_of_nonneg_left J (sq_nonneg δ),
    show 0 ≤ R^2*‖dyn c n‖ by positivity]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
