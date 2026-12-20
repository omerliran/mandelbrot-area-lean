module

public import MandelbrotArea.SurgeryRootFloorShare
public import MandelbrotArea.PostcriticalPartition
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
# Unique predecessors of postcritical points
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {U V : Set ℂ} {q : ℕ}

public theorem critical_in_orbit (c : ℂ) (i : ℕ) :
    critical i c ∈ orbitSet c := by
  refine subset_closure ⟨i+1,?_⟩
  change (quad c)^[i+1] 0 = critical i c
  rw [iterate_succ_apply,critical_eq,show quad c 0 = c by simp [quad]]

/-- Before a noncentral tile returns to the central tile, each
image point has a unique preimage in the whole orbit closure. -/
public theorem unique_tail (s : InfiniteReturns c) (h : Level c q U V)
    (p : 0 < i) (l : i < q) (a : x ∈ orbitSet c ∩ tile c q U i)
    (b : y ∈ orbitSet c) (t : i+j ≤ q)
    (e : (quad c)^[j] x = (quad c)^[j] y) : x = y := by
  obtain ⟨k,m,v⟩ := tower_closed h b
  have d : j+i ≡ j+k [MOD q] := by
    have u := label_step a j
    have g := pushed v j
    rw [← e] at g
    exact (label s h u.1).unique ⟨Nat.mod_lt _ h.pos,u.2⟩ ⟨Nat.mod_lt _ h.pos,g⟩
  obtain rfl := (Nat.ModEq.add_left_cancel' j d).eq_of_lt_of_lt l m
  have f : tile c q U i ⊆ (quad c)^[i] '' U := image_mono fun _ z ↦ z 0
  apply tail_inj h.restriction p l.le (f a.2) (f v)
  rw [show q-i=q-i-j+j by omega,iterate_add_apply,iterate_add_apply,e]

public theorem unique_next (s : InfiniteReturns c) (i : ℕ) (b : y ∈ orbitSet c)
    (e : quad c (critical i c) = quad c y) : critical i c = y := by
  obtain ⟨q,l,U,V,r⟩ := frequently_atTop.mp (infinite_iff.mp s) (i+2)
  have w : critical i c ∈ tile c q U (i+1) := by
    refine ⟨0,r.critical,?_⟩
    rw [iterate_succ_apply,critical_eq,show quad c 0 = c by simp [quad]]
  exact unique_tail (j:=1) s r (by omega) (by omega) ⟨critical_in_orbit _ _,w⟩ b l e

end
end MandelbrotArea.Periods.Surgery.RootFloor
