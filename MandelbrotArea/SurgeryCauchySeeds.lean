module

public import MandelbrotArea.SurgeryTurnStrict
public import MandelbrotArea.SurgeryTurnResponse
public import MandelbrotArea.DiskPullbacks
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inverse trees based outside the escape disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- The full tree over an arbitrary exterior target. -/
@[expose] public def nodes (c w : ℂ) : ℕ → Finset ℂ
  | 0 => {w}
  | n+1 => (nodes c w n).biUnion (lifts c)

public lemma mem_nodes : x ∈ nodes c w n ↔ (quad c)^[n] x = w := by
  induction n generalizing x with
  | zero => simp [nodes]
  | succ n ih =>
    simp only [nodes,Finset.mem_biUnion,lifted,ih,iterate_succ_apply]
    exact ⟨fun ⟨a,m,h⟩ ↦ h.symm ▸ m,fun m ↦ ⟨_,m,rfl⟩⟩

public lemma node_sum (c w : ℂ) (n : ℕ) (g : ℂ → ℂ) :
    ∑ x ∈ nodes c w (n+1), g x = ∑ a ∈ nodes c w n, ∑ x ∈ lifts c a, g x := by
  rw [nodes,Finset.sum_biUnion]
  intro x _ y _ b
  exact Finset.disjoint_left.mpr fun z u v ↦ b ((lifted.mp u).symm.trans (lifted.mp v))

public lemma growth_step (h : ‖c‖ ≤ 2) (a : 4 ≤ ‖x‖) :
    ‖x‖+2 < ‖quad c x‖ := by
  have b := norm_sub_le (x^2+c) c
  rw [add_sub_cancel_right,norm_pow] at b
  unfold quad
  nlinarith only [b,a,h]

public lemma escapes (h : ‖c‖ ≤ 2) (a : 4 ≤ ‖x‖) (n : ℕ) :
    ‖x‖+2 < ‖(quad c)^[n+1] x‖ := by
  induction n with
  | zero => exact growth_step h a
  | succ n ih =>
    rw [iterate_succ_apply']
    linarith only [ih,growth_step h (show 4 ≤ ‖(quad c)^[n+1] x‖ by linarith only [ih,a])]

public lemma inside (h : ‖c‖ ≤ 2) (a : 5 ≤ ‖w‖) (e : x ∈ nodes c w n) :
    ‖x‖ ≤ ‖w‖ := by
  apply mem_nodes.mp at e
  by_contra! t
  cases n with
  | zero => exact t.not_ge (le_of_eq (congrArg norm e))
  | succ n =>
    have b := escapes h (show 4 ≤ ‖x‖ by linarith) n
    rw [e] at b
    linarith only [b,t]
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
