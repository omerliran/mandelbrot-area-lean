module

public import MandelbrotArea.SurgeryRootFloorShiftJet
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
import Mathlib.Analysis.Complex.Liouville

/-!
# The interior case excludes concentration everywhere
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

/-- Uniformly bounded parameter derivatives exclude all atoms,
including at points outside the grand orbit of the critical point. -/
public theorem light_of_bounded (s : InfiniteReturns c) (p : 0 ≤ C)
    (K : ∀ n : ℕ, ‖deriv (critical n) c‖ ≤ C) (x : ℂ) : Light c x := by
  by_contra h
  obtain ⟨Z,H⟩ := heavy_past s h
  let G := fun t ↦ {v | (path c x Z t,v) ∈ closure (range (jet c))}
  obtain ⟨A,E⟩ := jet_compact s p K
  apply H.no_response s h (G:=G) (C:=C)
  constructor
  · intro t
    obtain ⟨⟨a,b⟩,l,f⟩ := A (H.path_orbit t)
    change a = _ at f
    exact ⟨b,by unfold G; simp only [mem_ofPred_eq,← f];exact l⟩
  · exact fun _ _ l ↦ E _ l
  intro t y l
  change (path c x Z (t+1),2*path c x Z t*y+1) ∈ closure (range (jet c))
  rw [H.path_step]
  exact jet_forward c (x:=(path c x Z t,y)) l

public lemma in_M_bound (a : c ∈ interior M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖deriv (critical n) c‖ ≤ C := by
  obtain ⟨r,p,F⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp a)
  refine ⟨2/r,by positivity,fun n ↦ ?_⟩
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    (critical_entire n).diffContOnCl (fun x l ↦ critical_bound (F (sphere_subset_closedBall l)) n)

/-- Any infinitely renormalizable parameter with even one
concentration point must belong to the boundary. -/
public theorem heavy_frontier (s : InfiniteReturns c) (h : ¬Light c x) : c ∈ frontier M := by
  refine ⟨subset_closure s.exceptional_mem.1,fun a ↦ ?_⟩
  obtain ⟨C,p,K⟩ := in_M_bound a
  exact h (light_of_bounded s p K x)

end
end MandelbrotArea.Periods.Surgery.RootFloor
