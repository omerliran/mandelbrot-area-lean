module

public import MandelbrotArea.ClosedChartCenter
public import MandelbrotArea.ClosedChartSquare
public import MandelbrotArea.ClosedChartFactor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Pulling back a centered closed chart through degree two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W K E : Set ℂ} {P C f g ψ φ : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- The complete pullback of a closed target centered at the critical
value, with the degree-two identity up to the outer circle. -/
public theorem ClosedChart.pull_centered (d : ClosedChart φ K)
    (h : QuadraticLike f E V) (m : K ⊆ V) (c : φ 0 = f 0) :
    ∃ g, ClosedChart g (E ∩ f ⁻¹' K) ∧ g 0 = 0 ∧
      ∀ z ∈ closedBall (0:ℂ) 1, f (g z) = φ (z^2) := by
  obtain ⟨u,v,a,b,l,e⟩ := h.degree_two
  obtain ⟨w,t,p⟩ := d.factor b m
  have i₀ : (0:ℂ) ∈ closedBall 0 1 := ball_subset_closedBall center_disk
  have q : w 0 = 0 := by
    apply b.bij.injOn (t.bij.mapsTo i₀).1 center_disk
    have v₀ := e 0 center_disk
    rw [l,zero_pow (by decide : 2 ≠ 0)] at v₀
    exact (p 0 i₀).trans (c.trans v₀)
  obtain ⟨g,o,j,k⟩ := t.square q
  have s : squarePre (disk ∩ v ⁻¹' K) ⊆ disk := fun _ h₀ => disk_unsquare h₀.1
  have r : u '' squarePre (disk ∩ v ⁻¹' K) = E ∩ f ⁻¹' K := by
    apply Subset.antisymm
    · rintro _ ⟨x₀,i,rfl⟩
      exact ⟨a.bij.mapsTo (s i),by rw [mem_preimage,e _ (s i)]; exact i.2⟩
    · rintro x₀ ⟨i,n⟩
      obtain ⟨z₀,y,rfl⟩ := a.bij.surjOn i
      rw [mem_preimage,e _ y] at n
      exact ⟨z₀,⟨disk_square y,n⟩,rfl⟩
  have u₀ := o.compose isOpen_ball s a.analytic a.bij.injOn
  rw [r] at u₀
  refine ⟨_,u₀,by simp [j,l],fun z₀ n => ?_⟩
  have y : z₀^2 ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp n)
  rw [comp_apply,e _ (s (o.bij.mapsTo n)),k _ n,p _ y]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
