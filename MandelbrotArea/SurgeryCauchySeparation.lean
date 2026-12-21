module

public import MandelbrotArea.SurgeryCauchyRoom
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
# Disjoint inverse disks across the entire tree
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
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma away (s : c ∈ M) (a : 5 ≤ ‖w‖) (e : x ∈ nodes c w n) (i : ℕ) :
    2 * room c n x ≤ dist (critical i c) x := by
  by_contra! t
  have b := ((node_disk s a e).2 _ (mem_ball.mpr t)).1
  rw [critical_eq,← iterate_add_apply,← critical_eq] at b
  exact free s a _ b

public lemma after (s : c ∈ M) (a : 5 ≤ ‖w‖)
    (e : (quad c)^[n] y ∈ ball w 1) (d : y ∈ nodes c w m) : m ≤ n := by
  by_contra! t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt t
  have b := dist_triangle w ((quad c)^[n] y) 0
  rw [dist_zero_right,dist_zero_right,dist_comm w] at b
  have p : 4 ≤ ‖(quad c)^[n] y‖ := by linarith only [a,b,mem_ball.mp e]
  have u := escapes (member_bound s) p k
  rw [← iterate_add_apply,show k+1+n=n+k+1 by omega,mem_nodes.mp d] at u
  linarith only [b,mem_ball.mp e,u]

public lemma apart (s : c ∈ M) (a : 5 ≤ ‖w‖) (e : x ∈ nodes c w n)
    (d : y ∈ nodes c w m) (u : y ∈ ball x (2*room c n x)) : n=m ∧ x=y := by
  obtain ⟨b,f⟩ := (node_disk s a e).2 y u
  have j := after s a b d
  have h : n ≤ m := by
    by_contra! t
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt t
    have v := escapes (member_bound s) (show 4 ≤ ‖w‖ by linarith only [a]) k
    rw [show m+k+1=k+1+m by omega,iterate_add_apply,mem_nodes.mp d] at b
    have p := dist_triangle ((quad c)^[k+1] w) w 0
    rw [dist_zero_right,dist_zero_right] at p
    linarith only [p,v,mem_ball.mp b]
  have l := h.antisymm j
  subst m
  exact ⟨rfl,(f (mem_nodes.mp d)).symm⟩
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
