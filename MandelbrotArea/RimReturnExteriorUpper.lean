module

public import MandelbrotArea.RimReturnExteriorChain
import Mathlib.Analysis.Complex.AbsMax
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
# Mass on the inner annulus from the supremum of the analytic part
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

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

public lemma analytic (h : Test.View u 0 F ℋ a v T) (d : R ≤ T) :
    AnalyticOnNhd ℂ (field a v ℋ) (QuadTransfer.Bands.zone 1 R) :=
  fun _ m ↦ regular h (zero_lt_one.trans m.1) (m.2.trans_le d)

public lemma integrable (h : Test.View u 0 F ℋ a v T) (d : R < T) :
    IntegrableOn (field a v ℋ) (QuadTransfer.Bands.zone 1 R) := by
  have k := (isCompact_closedBall (0:ℂ) R).diff (isOpen_ball (x:=(0:ℂ)) (ε:=1))
  have b : AnalyticOnNhd ℂ (field a v ℋ)
      (closedBall 0 R \ ball 0 1) := by
    intro z m
    exact regular h (zero_lt_one.trans_le (le_of_not_gt (fun t ↦ m.2 (mem_ball_zero_iff.mpr t))))
      ((mem_closedBall_zero_iff.mp m.1).trans_lt d)
  rw [zone_round]
  exact (b.continuousOn.integrableOn_compact k).mono_set
    (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)

public lemma poles (b : ‖a‖ ≤ 2) (e : ‖v‖ ≤ 2) (m : 1 ≤ ‖z‖) :
    ‖2*a/z^2+v/z‖ ≤ 6 := by
  have y := zero_lt_one.trans_le m
  have j : ‖2*a/z^2‖ ≤ 4 := by
    rw [norm_div,norm_mul,norm_pow,div_le_iff₀ (by positivity)]
    norm_num
    linarith only [b,one_le_pow₀ m (n:=2)]
  have i : ‖v/z‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ y]
    linarith only [e,m]
  exact (norm_add_le _ _).trans (by linarith only [j,i])

public lemma upper (h : Test.View u 0 F ℋ a v T) (d : R < T)
    (b : ‖a‖ ≤ 2) (e : ‖v‖ ≤ 2) (m : 0 ≤ M) (l : r ≤ R) (p : 0 ≤ R)
    (v₀ : ∀ z ∈ ball (0:ℂ) r, ‖ℋ z‖ ≤ M) :
    annular (field a v ℋ) r ≤ (6+M)*(4*R^2) := by
  have y : QuadTransfer.Bands.zone 1 r ⊆ ball (0:ℂ) R :=
    fun _ t ↦ mem_ball_zero_iff.mpr (t.2.trans_le l)
  have f : IntegrableOn (fun _ ↦ 6+M) (QuadTransfer.Bands.zone 1 r) (volume : Measure ℂ) :=
    integrableOn_const (measure_ne_top_of_subset y measure_ball_lt_top.ne)
  have z := (integrable h (l.trans_lt d)).norm
  apply le_trans (setIntegral_mono_on z f (zone_measurable _ _) ?_)
  · rw [setIntegral_const,smul_eq_mul,mul_comm]
    have a₀ := measureReal_mono (μ:=volume) y measure_ball_lt_top.ne
    rw [ball_area _ p] at a₀
    exact mul_le_mul_of_nonneg_left (a₀.trans (by
      linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg R)])) (by positivity)
  intro x w
  exact (norm_add_le _ _).trans
    (add_le_add (poles b e w.1.le) (v₀ _ (mem_ball_zero_iff.mpr w.2)))

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
