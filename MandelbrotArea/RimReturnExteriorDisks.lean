module

public import MandelbrotArea.RimReturnExteriorReturn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Disjoint inner disks and enlarged averaging disks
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

@[expose] public def ringSet (r : ℝ) (U : Set ℂ) := U \ closedBall 0 (r/4)

@[expose] public def clearance (r : ℝ) (U : Set ℂ) (z : ℂ) :=
  infDist z (ringSet r U)ᶜ

@[expose] public def width (r : ℝ) (ψ : ℂ → ℂ) := r*‖deriv ψ 0‖

@[expose] public def window (r : ℝ) (U : Set ℂ) (ψ : ℂ → ℂ) :=
  ball (ψ 0) (clearance r U (ψ 0)/4)

@[expose] public def share (r : ℝ) (U : Set ℂ) (ψ : ℂ → ℂ) :=
  (width r ψ / clearance r U (ψ 0))^2

namespace Branch
variable (h₁ : Branch c r U k ψ)
include h₁

public lemma width_pos : 0 < width r ψ := mul_pos h₁.nice.pos (norm_pos_iff.mpr
  (h₁.inv.inj.deriv_ne_zero isOpen_ball (mem_ball_self h₁.inv.pos)
    (h₁.inv.ana _ (mem_ball_self h₁.inv.pos))))

public lemma inner : ball (ψ 0) (width r ψ/4) ⊆ ψ '' U := by
  have b := h₁.nice.inner.trans h₁.span
  exact (koebe_quarter' (h₁.inv.ana.mono b) (h₁.inv.inj.mono b)).trans
    (image_mono h₁.nice.inner)

public lemma space : 64*width r ψ ≤ clearance r U (ψ 0) := by
  have b : ball (0:ℂ) (256*r) ⊆ ball 0 (1024*r) :=
    ball_subset_ball (by linarith only [h₁.nice.pos])
  have t : ball (ψ 0) (256*r*‖deriv ψ 0‖/4) ⊆ ringSet r U :=
    (koebe_quarter' (h₁.inv.ana.mono b) (h₁.inv.inj.mono b)).trans h₁.buffer.image_subset
  have y : (ringSet r U)ᶜ.Nonempty :=
    ⟨0,fun e ↦ e.2 (mem_closedBall_self (by linarith only [h₁.nice.pos]))⟩
  apply (le_infDist y).mpr
  intro z m
  rw [dist_comm]
  exact le_of_not_gt fun e ↦ m (t (mem_ball.mpr (by unfold width at e;linarith only [e])))

public lemma clearance_pos : 0 < clearance r U (ψ 0) :=
  lt_of_lt_of_le (mul_pos (by norm_num) h₁.width_pos) h₁.space

public lemma window_sub : window r U ψ ⊆ ringSet r U :=
  (ball_subset_ball (by linarith only [h₁.clearance_pos] :
    clearance r U (ψ 0)/4 ≤ clearance r U (ψ 0))).trans ball_infDist_compl_subset

public lemma large (v : z ∈ U) :
    16*dist (ψ z) (ψ 0) ≤ clearance r U (ψ 0) ∧
    ‖deriv ψ z‖ ≤ 2*‖deriv ψ 0‖ := by
  have d : dist z 0 < 2*r := mem_ball.mp (h₁.nice.outer v)
  have u := physical_growth h₁.inv.ana h₁.inv.inj
    (by linarith only [d,h₁.nice.pos] : 8*dist z 0 < 1024*r)
  refine ⟨le_trans ?_ h₁.space,u.2⟩
  unfold width
  linarith only [u.1,mul_le_mul_of_nonneg_right d.le (norm_nonneg (deriv ψ 0))]

public lemma average (v : z ∈ U) (i : IntegrableOn F (ringSet r U))
    (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    (clearance r U (ψ 0))^2*‖F (ψ z)‖ ≤ 1024*(∫ y in window r U ψ, ‖F y‖) := by
  have s : closedBall (ψ z) (4*(clearance r U (ψ 0)/32)) ⊆ window r U ψ := by
    intro y m
    exact mem_ball.mpr ((dist_triangle y (ψ z) (ψ 0)).trans_lt
      (by linarith only [mem_closedBall.mp m,(h₁.large v).1,h₁.clearance_pos]))
  have j := submean (by linarith only [h₁.clearance_pos] :
    0 < clearance r U (ψ 0)/32) s (h.mono h₁.window_sub)
    (i.mono_set h₁.window_sub)
  linarith only [j]

end Branch

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
