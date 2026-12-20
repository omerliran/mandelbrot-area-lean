module

public import MandelbrotArea.TileGrowthLabel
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The last and the central tile
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- The last tile equals the central tile because the restriction
maps its filled set onto itself. -/
public lemma full_wrap (h : Level c q U V) : tile c q U q = tile c q U 0 := by
  rw [tile_zero,tile]
  apply Set.SurjOn.image_eq_of_mapsTo _ Level.advance
  intro x a
  obtain ⟨φ,ψ,b,d,_,G⟩ := h.restriction.degree_two
  obtain ⟨y,Y,e⟩ := d.bij.surjOn (h.restriction.inside (subset_closure (a 0)))
  change ψ y = x at e
  let z := y^((↑(2:ℕ) : ℂ)⁻¹)
  have H : z^2 = y := Complex.cpow_nat_inv_pow y (by decide)
  have Z : z ∈ disk := by
    rw [disk,mem_ball,dist_zero_right] at Y ⊢
    rw [← H,norm_pow] at Y
    nlinarith only [Y,sq_nonneg (‖z‖-1)]
  have L : (quad c)^[q] (φ z) = x := by rw [G _ Z,H,e]
  refine ⟨φ z,?_,L⟩
  rintro (_|n)
  · exact b.bij.mapsTo Z
  rw [iterate_succ_apply,L]
  exact a n

public lemma positive_tile (h : Level c q U V) (i : Fin q) :
    tile c q U (i.val+1) = tile c q U ((i.val+1)%q) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with G|G
  · rw [Nat.mod_eq_of_lt G]
  change i.val+1 = q at G
  rw [G,Nat.mod_self,full_wrap h]

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
