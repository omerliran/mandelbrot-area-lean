module

public import MandelbrotArea.SurgeryRootFloorShiftCancellation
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
# A compact family of parameter responses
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

/-- The simultaneous motion of a point and its parameter derivative. -/
@[expose] public def advanceJet (c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (quad c p.1, 2*p.1*p.2+1)

@[expose] public def jet (c : ℂ) (n : ℕ) := (advanceJet c)^[n] (0,0)

public lemma jet_start (c : ℂ) (n : ℕ) :
    jet c (n+1) = (critical n c, deriv (critical n) c) := by
  induction n with
  | zero =>
    change (quad c 0,2*(0:ℂ)*0+1) = _
    simp [quad,critical]
  | succ n ih =>
    unfold jet at *
    rw [iterate_succ_apply',ih,param_succ]
    rfl

public lemma jet_fst (c : ℂ) (n : ℕ) : (jet c n).1 = point c 0 n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [point_step,← h,jet,iterate_succ_apply']
    rfl

public lemma jet_forward (c : ℂ) :
    MapsTo (advanceJet c) (closure (range (jet c))) (closure (range (jet c))) := by
  have G : MapsTo (advanceJet c) (range (jet c)) (range (jet c)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,iterate_succ_apply' _ _ _⟩
  exact G.closure (by unfold advanceJet quad;fun_prop)

/-- A uniform bound on the parameter derivatives gives a compact
set of tangent vectors over the entire closed critical orbit. -/
public theorem jet_compact (s : InfiniteReturns c) (p : 0 ≤ C)
    (K : ∀ n : ℕ, ‖deriv (critical n) c‖ ≤ C) :
    let Q := closure (range (jet c))
    (orbitSet c ⊆ Prod.fst '' Q) ∧ ∀ a ∈ Q, ‖a.2‖ ≤ C := by
  let Q := closure (range (jet c))
  have D : Q ⊆ (orbitSet c ×ˢ closedBall (0:ℂ) C) := by
    apply closure_minimal _ ((orbitSet_compact s).isClosed.prod isClosed_closedBall)
    rintro _ ⟨i,rfl⟩
    refine ⟨subset_closure ⟨i,(jet_fst c i).symm⟩,?_⟩
    rw [mem_closedBall_zero_iff]
    cases i with
    | zero => exact (show ‖(0:ℂ)‖ ≤ C by simpa using p)
    | succ i => rw [jet_start]; exact K i
  have k : IsCompact Q :=
    ((orbitSet_compact s).prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure D
  refine ⟨closure_minimal ?_ (k.image continuous_fst).isClosed,fun _ a ↦
    mem_closedBall_zero_iff.mp (D a).2⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨jet c i,subset_closure ⟨i,rfl⟩,jet_fst c i⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
