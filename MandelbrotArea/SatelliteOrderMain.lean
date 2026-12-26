module

public import MandelbrotArea.SatelliteOrderSeparation
import all MandelbrotArea.SimpleCocycle
import Ray.Analytic.Analytic
import Mathlib.Topology.Order.LeftRight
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
# Pointwise coverage for satellite jumps above the quadratic threshold
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Julia Envelope Fan
variable {a c x w : ℂ} {d h p q i j r n : ℕ} {W : ℕ → ℂ} {U V K S : Set ℂ}
    {F χ g : ℂ → ℂ} {T : ℝ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}

public theorem SatelliteNest.infinite (u : SatelliteNest c Q Y Z) : InfiniteReturns c := by
  apply Envelope.infinite_iff.mpr
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨i,h⟩ := (u.strict.tendsto_atTop.eventually (eventually_ge_atTop n)).exists
  exact ⟨Q i,h,_,_,u.level i⟩

/-- The same constant tests every satellite tail starting at any
group period. Arbitrarily late violations imply the coverage inequality. -/
public theorem satellite_jump_coverage :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}, SatelliteNest c Q Y Z →
      (∃ᶠ i : ℕ in atTop, C * (Q i : ℝ)^2 < (Q (i+1):ℝ)) → Ample c := by
  obtain ⟨C,p,b⟩ := contact_separation
  refine ⟨C,p,?_⟩
  intro c Q Y Z u w
  by_contra f
  obtain ⟨N,h⟩ := b u.infinite f
  obtain ⟨i,l,v⟩ := (w.and_eventually
    (u.strict.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  have step := u.strict (Nat.lt_succ_self i)
  obtain ⟨x,g,_⟩ := u.contact i
  have z : ¬ Disjoint (tile c (Q (i+1)) (Y (i+1)) 0)
      (tile c (Q (i+1)) (Y (i+1)) (Q i)) := by
    apply not_disjoint_iff_nonempty_inter.mpr
    refine ⟨x,by rw [tile_zero]; exact g.inside,?_⟩
    simpa only [Nat.mod_self,iterate_zero_apply] using g.common step
  have j := h (v.trans step.le) (u.level (i+1)) g.pos step z
  rw [Nat.sub_zero,Nat.gcd_eq_right g.divides] at j
  exact l.not_ge j

/-- Any uncovered parameter with infinite returns admits a satellite
tail whose successive periods satisfy an eventual quadratic bound. -/
public theorem remaining_satellites :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℂ, InfiniteReturns c → ¬ Ample c →
      ∃ (Q : ℕ → ℕ) (Y Z : ℕ → Set ℂ), SatelliteNest c Q Y Z ∧
         ∀ᶠ i in atTop, (Q (i+1):ℝ) ≤ C*(Q i:ℝ)^2 := by
  obtain ⟨C,p,a⟩ := satellite_jump_coverage
  refine ⟨C,p,?_⟩
  intro c t f
  obtain ⟨Q,Y,Z,u⟩ := (primitive_or_satellite t).resolve_left (fun h => f (Surface.primitive_coverage h))
  refine ⟨Q,Y,Z,u,?_⟩
  exact (not_frequently.mp (mt (a u) f)).mono (fun _ v => le_of_not_gt v)

end
end MandelbrotArea.Periods.Renorm.Coverage
