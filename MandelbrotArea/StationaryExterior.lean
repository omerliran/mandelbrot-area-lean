module

public import MandelbrotArea.StationaryConfiguration
public import MandelbrotArea.StationaryExteriorVanish
public import MandelbrotArea.StationaryExteriorControl
public import MandelbrotArea.StationaryInfinity
public import MandelbrotArea.StationaryRegularSet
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
# Vanishing from exterior control and finite overlap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
open Focus
namespace Configuration
variable {ι : Type} (L : Configuration ι)

/-- Nontriviality survives at arbitrarily large distances. -/
public theorem far (R : ℝ) : ∃ z : ℂ, R < ‖z‖ ∧ z ∉ E L.A L.U ∧ L.q z ≠ 0 := by
  have ne : {z : ℂ | R < ‖z‖}.Nonempty := by
    refine ⟨((|R|+1:ℝ):ℂ),?_⟩
    change R < ‖((|R|+1:ℝ):ℂ)‖
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith only [le_abs_self R]
  obtain ⟨x,hx,h⟩ := (regular_dense L.an L.peak).exists_mem_open
    (isOpen_lt continuous_const continuous_norm) ne
  exact ⟨x,h,hx⟩

/-- If a representative of q is analytic near infinity and the
total phase loss there is uniformly bounded, the variation vanishes.
This applies both to finitely many marks and to removable marks. -/
public theorem exterior {Q : ℂ → ℂ} {R₀ C B : ℝ}
    (an : AnalyticOnNhd ℂ Q {z : ℂ | R₀ < ‖z‖})
    (growth : ∀ z : ℂ, R₀ < ‖z‖ → ‖Q z‖ ≤ C * (1+‖z‖)^3)
    (agree : ∀ z ∈ (E L.A L.U)ᶜ, Q z = L.q z)
    (prod : ∀ z : ℂ, R₀ < ‖z‖ → L.T z = L.v z ^ 2 * Q z)
    (bp : 0 ≤ B)
    (bound : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | R₀ < ‖z‖} →
      (∀ z ∈ K, Q z ≠ 0) → (∫ z in K, phase L.θ (L.S z) (Q z)) ≤ B) :
    ∀ z, L.S z = 0 := by
  have nz (r : ℝ) : ∃ z : ℂ, r < ‖z‖ ∧ Q z ≠ 0 := by
    obtain ⟨z,h,m,n⟩ := L.far r
    exact ⟨z,h,(agree z m).trans_ne n⟩
  obtain ⟨m,l,h,r,lp,hp,rp,b⟩ := infinity an growth nz
  let R := max R₀ r
  have far₀ (z : ℂ) (hz : R < ‖z‖) : R₀ < ‖z‖ := (le_max_left R₀ r).trans_lt hz
  have a : AnalyticOnNhd ℂ Q {z : ℂ | R < ‖z‖} := fun z hz ↦
    an z (far₀ z hz)
  have growth' (z : ℂ) (hz : R < ‖z‖) := b z ((le_max_right _ _).trans_lt hz)
  have mass' (K : Set ℂ) (k : IsCompact K) (sub : K ⊆ {z : ℂ | R < ‖z‖}) :
      (∫ z in K, phase L.θ (L.S z) (Q z)) ≤ B := by
    refine bound K k (fun w hz ↦ far₀ w (sub hz)) ?_
    intro z hz
    have p : 0 < ‖z‖ := ((zero_lt_one.trans_le rp).trans_le (le_max_right R₀ r)).trans (sub hz)
    exact norm_pos_iff.mp ((mul_pos lp (zpow_pos p m)).trans_le (growth' z (sub hz)).1)
  obtain ⟨D,dp,ctrl⟩ := exterior_control a L.aS L.unit lp hp bp growth' mass'
  exact exterior_vanish (R₀ := R) (q := Q) L.av L.aT L.initial.1 L.second L.initial.2
    L.dt lp dp (fun z hz ↦ ⟨prod z (far₀ z hz),(growth' z hz).1⟩) ctrl

/-- For finitely many marks the global multiplicity bound suffices.
Neither a choice of fundamental sector nor an enumeration of the
rotations is needed. -/
public theorem finite (fin : (E L.A L.U).Finite) : ∀ z, L.S z = 0 := by
  obtain ⟨r,inside⟩ := fin.isBounded.subset_closedBall (0:ℂ)
  have clear (z : ℂ) (hz : r+1 < ‖z‖) (y : ℂ) (hy : y ∈ E L.A L.U) : 1 ≤ dist z y := by
    have yr := mem_closedBall_zero_iff.mp (inside hy)
    have b := dist_triangle z y 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith only [yr,b,hz]
  have off (z : ℂ) (hz : r+1 < ‖z‖) : z ∈ (E L.A L.U)ᶜ :=
    fun m ↦ zero_lt_one.not_ge ((clear z hz z m).trans_eq (dist_self z))
  obtain ⟨C,_,g⟩ := limit_growth L.t zero_lt_one
  have bp : 0 ≤ ((E L.A L.U).ncard:ℝ) * (60 * π) * L.d :=
    mul_nonneg (by positivity) L.dn
  refine L.exterior (R₀ := r+1) (Q := L.q) (C := C) (fun z hz ↦ L.an z (off z hz))
    (fun z hz ↦ g z (clear z hz)) (fun _ _ ↦ rfl) (fun z hz ↦ (L.away z (off z hz)).1) bp ?_
  intro K k sub nz
  exact L.mass K k (fun z m ↦ ⟨off z (sub m),nz z m⟩) (finite_overlap L.mu fin K k)

end Configuration

end
end MandelbrotArea.Periods.Stationary
