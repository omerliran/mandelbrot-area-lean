module

public import MandelbrotArea.LittleBoundaryCycle
public import MandelbrotArea.TransversePullback
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Nonconstancy from pointwise principal charts of a fixed return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

/-- Pointwise straightening data on the connectedness locus. No
parameter dependence of the individual charts is assumed. -/
public structure Straight (n : ℕ) (U V : Set ℂ) (c w : ℂ) : Prop where
  buffer : closure (source n U V c) ⊆ U
  ql : QuadraticLike ((quad c)^[n]) (source n U V c) V
  connected : (0:ℂ) ∈ little n U V c
  target : w ∈ M
  chart : ∃ h : ℂ ≃ₜ ℂ, Chart ((quad c)^[n]) (little n U V c) w h

public lemma Straight.parameter (h : Straight n U V c w) (p : 0 < n) : c ∈ M :=
  Capture.parameter h.ql h.connected p

public lemma no_attracting (p : 0 < n) (d : ∀ᶠ c in 𝓝 a, Straight n U V c w) :
    a ∉ attracting := by
  intro j
  have h := d.self_of_nhds
  obtain ⟨m,z,k,i,t,l⟩ := interior_cycle p h.ql h.connected j
  obtain ⟨H,u⟩ := h.chart
  obtain ⟨q,b,g⟩ := u.cycle i t
  have e : Periods.level (n*m) ‖mulAt w (H z) m‖ ∈ 𝓝 a := by
    filter_upwards [d] with c s
    obtain ⟨G,y⟩ := s.chart
    exact y.level q b
  obtain ⟨r,r₀,v⟩ := Metric.mem_nhds_iff.mp e
  exact (isOpen_ball.measure_pos volume (nonempty_ball.mpr r₀)).ne'
    (measure_mono_null v (small_level (Nat.mul_pos p k) (norm_nonneg _)
      (by rw [g]; exact l)))

public lemma all_repelling (p : 0 < n) (d : ∀ᶠ c in 𝓝 a, Straight n U V c w) :
    Repelling a := by
  have s : a ∈ interior M := mem_interior_iff_mem_nhds.mpr (d.mono fun _ h ↦ h.parameter p)
  exact repelling_of_exceptional ⟨interior_subset s,no_attracting p d⟩
    (fun r ↦ (NeutralCycle.boundary r).2 s)

/-- The obstruction to a constant connected disk. Applies to every
positive return time, with no classification of return combinatorics. -/
public theorem no_constant (p : 0 < n) (o : IsOpen U) (v : IsOpen V) (j : closure U ⊆ V) :
    ¬∀ᶠ c in 𝓝 a, Straight n U V c w := by
  intro d
  have h := d.self_of_nhds
  have r := all_repelling p d
  obtain ⟨B,b⟩ := nearby p o v j h.buffer h.ql (d.mono fun _ k ↦ k.parameter p) r
  have e : ∀ᶠ c in 𝓝 a, a = c := by
    filter_upwards [d,d.eventually_nhds,b] with c t k u
    obtain ⟨H,m,y,q,l,i⟩ := u (all_repelling p k) t.ql
    obtain ⟨h₁,s⟩ := h.chart
    obtain ⟨h₂,g⟩ := t.chart
    exact same_parameter h.target p r h.ql h.connected s g m y q l i
  obtain ⟨c,t,k⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:={a}ᶜ))).exists
  exact k t.symm

/-- The remaining family hypothesis is interpolation. Nonconstancy
is now a consequence of the single-map data. -/
public theorem pullback (p : 0 < n) (o : IsOpen U) (v : IsOpen V) (j : closure U ⊆ V)
    (s : ∀ c ∈ X, Straight n U V c (f c)) (l : ∀ c ∈ X, Interpolates f X M c)
    (b : volume T = 0) : volume (X ∩ f ⁻¹' T) = 0 := by
  apply interpolation_pullback l _ b
  intro x _ i
  apply no_constant (a:=x) (w:=f x) p o v j
  filter_upwards [i] with y q
  rw [← q.2]
  exact s y q.1

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
