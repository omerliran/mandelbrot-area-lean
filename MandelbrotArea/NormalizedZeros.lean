module

public import MandelbrotArea.MovingZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Affine normalization of the precritical set

Fix two distinct moving branches. Prescribing values off the
parameter disk makes evaluation injective on the family of labels.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky

@[expose] public def coord (g Y f : ℂ → ℂ) (t : ℂ) := (f t-g t)/(Y t-g t)

public structure Basis (b : ℂ) (R : ℝ) (n : ℕ) (g Y : ℂ → ℂ) : Prop where
  free : clear b R n
  origin : Pull b R n g
  unit : ∃ i ≤ n, Pull b R i Y
  apart : ∀ t ∈ ball b R, Y t ≠ g t

@[expose] public def marks (b : ℂ) (R : ℝ) (n : ℕ) (g Y : ℂ → ℂ) :=
  {Z : ℂ → ℂ | (∀ t ∉ ball b R, Z t = Z b) ∧
    ∃ i ≤ n, ∃ f, Pull b R i f ∧ EqOn Z (coord g Y f) (ball b R)}

namespace Basis
variable (h : Basis b R n g Y)
include h

public lemma sub (p : x ∈ ball b R) : Y x-g x ≠ 0 := sub_ne_zero.mpr (h.apart _ p)

public lemma ana : AnalyticOnNhd ℂ Y (ball b R) := by
  obtain ⟨_,_,w⟩ := h.unit
  exact w.ana

public lemma chart (a : AnalyticOnNhd ℂ f (ball b R)) :
    AnalyticOnNhd ℂ (coord g Y f) (ball b R) :=
  fun _ p ↦ ((a _ p).sub (h.origin.ana _ p)).div ((h.ana _ p).sub (h.origin.ana _ p))
    (h.sub p)

public lemma zero : 0 ∈ marks b R n g Y :=
  ⟨fun _ _ ↦ rfl,n,le_rfl,g,h.origin,fun _ _ ↦ by simp [coord]⟩

public lemma one : 1 ∈ marks b R n g Y := by
  obtain ⟨i,l,t⟩ := h.unit
  exact ⟨fun _ _ ↦ rfl,i,l,Y,t,fun _ p ↦ (div_self (h.sub p)).symm⟩

public lemma same {f' : ℂ → ℂ} (p : x ∈ ball b R) (e : coord g Y f x = coord g Y f' x) :
    f x = f' x :=
  sub_left_inj.mp ((div_left_inj' (h.sub p)).mp e)

public lemma fixed (p : x ∈ ball b R) :
    InjOn (fun Z ↦ Z x) (marks b R n g Y) := by
  rintro Z ⟨z,i,l,f,k,r⟩ W ⟨w,j,m,F,q,t⟩ v
  have d := h.same p ((r p).symm.trans (v.trans (t p)))
  have y := (agreement h.free p l m k q d).2
  have a : EqOn Z W (ball b R) := by
    intro u o
    rw [r o,t o,coord,coord,y o]
  funext u
  by_cases o : u ∈ ball b R
  · exact a o
  rw [z u o,w u o]
  exact a (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp p)))

public theorem frame : Frame (marks b R n g Y) b R := by
  refine ⟨h.zero,h.one,?_,fun _ v ↦ h.fixed v⟩
  rintro Z ⟨_,i,_,f,k,v⟩ t p
  exact (h.chart k.ana _ p).congr (v.eventuallyEq_of_mem (isOpen_ball.mem_nhds p)).symm

public theorem finite (p : x ∈ ball b R) : (marks b R n g Y).Finite := by
  apply Set.Finite.of_finite_image _ (h.fixed p)
  apply ((zeros_finite x n).image (fun z ↦ (z-g x)/(Y x-g x))).subset
  rintro _ ⟨Z,⟨_,i,l,f,k,v⟩,rfl⟩
  exact ⟨f x,⟨i,l,k.ends _ p⟩,(v p).symm⟩

end Basis

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
