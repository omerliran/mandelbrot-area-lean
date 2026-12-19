module

public import MandelbrotArea.SurgeryFlightPressureNormal
public import MandelbrotArea.RimReturnGapPowerDiaAnchorRates
public import MandelbrotArea.SurgeryFlightInteriorUniform
public import MandelbrotArea.RimReturnExteriorCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Normalized first entry charts with separated marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter

public structure Marker (c : ℂ) (k n : ℕ) (G : ℂ → ℂ) (p v : ℂ) (K : ℝ) : Prop where
  time : n ≤ k
  family : Family G K
  guard : 1 ≤ K*(1-‖p‖)
  zero : G p = 0
  scale : 1 ≤ ‖v‖
  size : ‖v‖ ≤ K
  strong : 1 ≤ K*‖dyn c (n+1)‖
  maps : ∀ y ∈ ball (0:ℂ) 1,
    (quad c)^[n] (c + critical k c^2*G y) = critical k c*v*y
  first : ∀ i < n, ‖critical k c‖*‖v‖ ≤ ‖critical i c‖

namespace Marker
variable (h : Marker c k n G p v K)
include h

public lemma norm : 1 ≤ K := h.scale.trans h.size
public lemma inside : ‖p‖ < 1 :=
  sub_pos.mp (pos_of_mul_pos_right (one_pos.trans_le h.guard) h.family.pos.le)

public lemma final : critical n c = critical k c*v*p := by
  have t := h.maps p (mem_ball_zero_iff.mpr h.inside)
  rwa [h.zero,mul_zero,add_zero,← critical_eq] at t

public lemma close : ‖critical n c‖ ≤ K*‖critical k c‖ := by
  rw [h.final,norm_mul,norm_mul,mul_comm K]
  exact (mul_le_of_le_one_right (by positivity) h.inside.le).trans
    (mul_le_mul_of_nonneg_left h.size (norm_nonneg _))

public lemma mono (j : K ≤ A) : Marker c k n G p v A := by
  have w := h.family
  refine ⟨h.time,⟨w.analytic,w.injective,w.base.trans j,w.upper.trans j,
      w.lower.trans (mul_le_mul_of_nonneg_right j (norm_nonneg _))⟩,
    h.guard.trans (mul_le_mul_of_nonneg_right j (sub_nonneg.mpr h.inside.le)),
    h.zero,h.scale,h.size.trans j,
    h.strong.trans (mul_le_mul_of_nonneg_right j (norm_nonneg _)),h.maps,h.first⟩

public lemma root : (quad c)^[n] (c + critical k c^2*G 0) = 0 := by
  simpa using h.maps 0 (mem_ball_self one_pos)

public lemma apart (s : InfiniteReturns c) {u w : ℂ} (t : Marker c k i F u w K) (l : i < n) :
    1 ≤ 4*K*dist (F 0) (G 0) := by
  have y : F 0 ∉ G '' ball 0 1 := by
    rintro ⟨z,m,e⟩
    have d := h.maps _ m
    rw [e,show n = n-i-1+1+i by omega,iterate_add_apply,t.root,
      iterate_succ_apply,quad,zero_pow (by decide),zero_add,← critical_eq] at d
    have p := norm_pos_iff.mpr (s.no_center k)
    have v := one_pos.trans_le h.scale
    have r := h.first (n-i-1) (by omega)
    rw [d,norm_mul,norm_mul] at r
    exact (mul_lt_of_lt_one_right (mul_pos p v) (mem_ball_zero_iff.mp m)).not_ge r
  have b : 1*‖deriv G 0‖/4 ≤ dist (F 0) (G 0) :=
    le_of_not_gt fun l ↦ y (koebe_quarter' h.family.analytic h.family.injective (mem_ball.mpr l))
  linarith only [h.family.lower,mul_le_mul_of_nonneg_left b h.family.pos.le]

end Marker

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
