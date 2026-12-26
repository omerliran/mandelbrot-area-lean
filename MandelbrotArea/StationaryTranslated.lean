module

public import MandelbrotArea.StationaryConfiguration
public import MandelbrotArea.StationaryStripOverlap
public import MandelbrotArea.StationaryPeriodicVanish
public import MandelbrotArea.StationaryPeriodicInputs
public import MandelbrotArea.StationaryEndBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Vanishing for translated configurations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
open Focus
namespace Configuration
variable {ι : Type} (L : Configuration ι)

/-- A compact patch of real width strictly below one cannot meet a
nontrivial translate. Its location relative to the integers is arbitrary. -/
public theorem narrow (tr : Translations L.A L.U)
    (marks : E L.A L.U = range (fun m : ℤ ↦ (m:ℂ)))
    (K : Set ℂ) (hk : IsCompact K) (small : ∀ x ∈ K, ∀ y ∈ K, |x.re - y.re| < 1) :
    ∀ᶠ i in (L.U : Filter ι), ForwardMultiplicity (L.A i).c (L.A i).p (L.A i).Ψ K 1 := by
  apply disjoint_overlap L.mu K hk
  intro k a b t nz x hx hit
  have mem := t.mem
  rw [marks] at mem
  obtain ⟨m,rfl⟩ := mem
  rw [tr t,one_mul] at hit
  have s := small _ hit _ hx
  rw [Complex.add_re,Complex.intCast_re,add_sub_cancel_right] at s
  obtain ⟨lo,hi⟩ := abs_lt.mp s
  have l : -1 < m := by exact_mod_cast lo
  have r : m < 1 := by exact_mod_cast hi
  exact nz (by simp only [show m = 0 by omega, Int.cast_zero])

/-- On the two ends of the periodic cylinder the variation vanishes.
The decay of phase mass on disks follows from the same uniform bound
on arbitrarily long narrow patches of the cylinder. -/
public theorem translated (nonzero : L.d ≠ 0) (tr : Translations L.A L.U) :
    ∀ z, L.S z = 0 := by
  obtain ⟨marks,pv⟩ := tr.classify L.mu L.av L.initial.2 (equivariant L.mu L.conv L.av)
  obtain ⟨ps,pq,B,C,model⟩ := periodic_inputs L.mu L.an L.t L.td L.conv L.av L.aS
    (fun z hz ↦ (L.away z hz).2) tr marks pv
  rw [marks] at model
  obtain ⟨R,K,M,r,k,_,bounds⟩ := periodic_end_bounds (Complex.ofReal_ne_zero.mpr nonzero) model
  have off (z : ℂ) (hz : R < |z.im|) : z ∈ (E L.A L.U)ᶜ := by
    rw [marks]
    rintro ⟨m,rfl⟩
    rw [Complex.intCast_im,abs_zero] at hz
    linarith only [hz,r]
  have an : AnalyticOnNhd ℂ L.q {z : ℂ | R < |z.im|} := fun z hz ↦ L.an z (off z hz)
  refine periodic_vanish (B := (↑(1:ℕ):ℝ) * (60 * π) * L.d) (K := K) (M := M)
    an L.av L.aT L.aS L.unit k (fun z hz ↦ bounds z hz.le) (fun z hz ↦ pq z (off z hz)) pv ps
    L.initial.1 L.second L.initial.2 L.dt (fun z hz ↦ (L.away z (off z hz)).1) ?_
  intro W hW sub small
  exact L.mass W hW (fun z hz ↦ ⟨off z (sub hz),(bounds z (le_of_lt (sub hz))).1⟩)
    (L.narrow tr marks W hW small)

end Configuration

end
end MandelbrotArea.Periods.Stationary
