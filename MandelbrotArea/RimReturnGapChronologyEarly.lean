module

public import MandelbrotArea.RimReturnGapChronologyLift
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
# An early fold costs at most a fixed multiple of the logarithmic derivative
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
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Strip
variable (t : Strip c n (i+1) R g)
include t

public lemma off_center (s : c ∉ attracting) (d : g v = c) : 0 < ‖v‖ := by
  apply norm_pos_iff.mpr
  intro a
  rw [a,t.toDomain.equation,quad,add_eq_right] at d
  exact pow_ne_zero 2 (LocalSize.no_zero s i) d

public lemma early (s : c ∉ attracting) (p : 0 < ρ)
    (e : v ∈ Renorm.disk) (d : g v = c) :
    ∃ f, Strip c n i R f ∧
      ρ*FoldScale.weight c i f ≤ ρ*FoldScale.weight c (i+1) g + 32*(ρ*FoldScale.rate c i) := by
  have x := t.off_center s d
  obtain ⟨φ,E⟩ := bypass x (mem_ball_zero_iff.mp e)
  obtain ⟨f,w,a⟩ := t.cut e d E
  refine ⟨f,w,bypass_growth x (mul_nonneg p.le (rate_nonneg c i))
    (mul_nonneg p.le (weight_nonneg c (i+1) g)) (by rw [mul_assoc,a]) E.low E.loss ?_⟩
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < (2:ℕ))
  have U : u ∈ Renorm.disk := by
    rw [Renorm.disk,mem_ball_zero_iff,norm_pow] at e
    exact mem_ball_zero_iff.mpr (by nlinarith only [e])
  have Z := t.toDomain.fold_cost s U d
  rw [norm_pow]
  linarith only [mul_le_mul_of_nonneg_left Z p.le]

end Strip

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
