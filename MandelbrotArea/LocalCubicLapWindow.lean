module

public import MandelbrotArea.LocalCubicLapDisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Univalence on one disk through arbitrarily many complete returns
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

public lemma advance (h : Pull c p n U V φ ψ w) :
    ∃ g, MapsTo g (window w) (window w) ∧ InjOn g (window w) ∧
      ∀ z ∈ window w, (quad c)^[n+1] (tailChart c n U ψ z) = tailChart c n U ψ (g z) := by
  obtain ⟨f,a,t,e,j⟩ := h.transition
  have d : InjOn f disk := by
    intro x hx y hy b
    apply h.target.bij.injOn hx hy
    rw [← j _ hx,← j _ hy,b]
  let g := fun z ↦ f z ^ 2
  have v : MapsTo g disk disk := fun _ l ↦ disk_square (t l)
  have u : AnalyticOnNhd ℂ g disk := fun _ l ↦ (a _ l).pow 2
  refine ⟨g,?_,square_inj h.inside a t e d,?_⟩
  · intro z l
    have b := Surgery.Flow.pick u v (mem_ball_zero_iff.mp (disk_square h.inside))
      (mem_ball_zero_iff.mp l.1)
    rw [show g (w^2) = w^2 by unfold g; rw [e]] at b
    exact ⟨v l.1,b.trans_lt l.2⟩
  intro z l
  rw [iterate_succ_apply',h.toCharts.tail_equation l.1,
    show g z = f z^2 from rfl,h.toCharts.tail_value (t l.1),j _ l.1]

/-- A single univalence domain in the critical value coordinate
survives indefinitely. -/
public lemma injective (h : Pull c p n U V φ ψ w) (i : ℕ) :
    InjOn (track c n U ψ i) (window w) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i n with b|b
    · exact (h.toCharts.track_inj b).mono (fun _ v ↦ v.1)
    obtain ⟨g,m,d,j⟩ := advance h
    have y := ih (i-(n+1)) (by omega)
    intro x hx z hz e
    apply d hx hz
    apply y (m hx) (m hz)
    rw [track,comp_apply,comp_apply,← j x hx,← j z hz,← iterate_add_apply,
      ← iterate_add_apply,Nat.sub_add_cancel b]
    exact e

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
