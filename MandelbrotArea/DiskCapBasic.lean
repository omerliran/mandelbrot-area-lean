module

public import MandelbrotArea.DiskRimMain
public import MandelbrotArea.CapJoinEdges
public import MandelbrotArea.SingleTestMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A fixed choice of radial paths on closed disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}

/-- Fix one centered chart per mark for the entire family. -/
public structure DiskFrames (M : Set ℂ) (D : ℂ → Set ℂ) (χ : ℂ → ℂ → ℂ) : Prop where
  layer : DiskLayer M D
  chart : ∀ a ∈ M, ClosedChart (χ a) (D a)
  center : ∀ a ∈ M, χ a 0 = a

/-- Inverse coordinates taken on the closed disk include every rim tip. -/
@[expose] public def closedCoord (C : ℂ → ℂ) (z : ℂ) (t : I) :=
  (t.val : ℂ) * invFunOn C (closedBall 0 1) z

public theorem ClosedChart.coord_mem (d : ClosedChart C K) (v : z ∈ K) (t : I) :
    closedCoord C z t ∈ closedBall 0 1 := by
  have b := mem_closedBall_zero_iff.mp (invFunOn_pos (d.bij.surjOn v)).1
  rw [closedCoord,mem_closedBall_zero_iff,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans b

/-- The path from the center to a specified point, including a rim point. -/
@[expose] public def ClosedChart.radiusPath (d : ClosedChart C K) (v : z ∈ K) : C(I,ℂ) :=
  ⟨fun t => C (closedCoord C z t),d.reg.continuousOn.comp_continuous
    (by unfold closedCoord; fun_prop) (d.coord_mem v)⟩

/-- Values away from a marked disk are unused. This supplies a common
family of continuous paths without proof arguments at each occurrence. -/
@[expose] public def DiskFrames.cap (f : DiskFrames M D χ) (a z : ℂ) : C(I,ℂ) :=
  if v : a ∈ M ∧ z ∈ D a then (f.chart a v.1).radiusPath v.2 else ContinuousMap.const I a

public theorem DiskFrames.cap_eq (f : DiskFrames M D χ) (u : a ∈ M) (w : z ∈ D a) :
    f.cap a z = (f.chart a u).radiusPath w :=
  dite_eq_left ⟨u,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
