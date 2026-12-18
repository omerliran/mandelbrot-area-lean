module

public import MandelbrotArea.SurgeryShiftBridgeReturn
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A uniform parameter margin around the contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

namespace ReturnAt
variable (h₀ : ReturnAt c a R δ B i j n W) (p₀ : 0 < δ)
include h₀ p₀

omit p₀ in
public lemma margin :
    dist a c + δ/2*dist a c + δ/2*dist a c ≤ R := by
  linarith only [h₀.room]

omit h₀ in
public lemma width (c a : ℂ) :
    dist a c + δ/2*dist a c ≤ (1+2/δ)*(δ/2*dist a c) := by
  exact le_of_eq (by field_simp; ring)

public lemma core :
    Punctures.Core c R (dist a c+δ/2*dist a c) (δ/2*dist a c) (2*(1+2/δ)) :=
  ⟨mul_pos (half_pos p₀) h₀.positive,by linarith only [h₀.margin],
    by linarith only [width p₀ c a]⟩

@[expose] public def meeting (h : ReturnAt c a R δ B i j n W) (p : 0 < δ) :
    MeetingAt where
  c := c
  R := R
  r := dist a c
  D := δ/2*dist a c
  H := 2*(1+2/δ)
  n := j
  a := a
  g := follow W
  Q := critical (i+1)
  pos := h.positive
  core := ⟨(h.core p).pos,by linarith only [(h.core p).pos,(h.core p).room],
    by linarith only [(h.core p).pos,(h.core p).scale]⟩
  free := h.free
  loc := mem_closedBall.mpr le_rfl
  target := h.goal
  ana := fun z _ ↦ (critical_entire _).analyticAt z
  last := h.branch.forward.ana
  protectedQ := fun _ u ↦ h.untouched u
  protectedG := fun _ u ↦ h.safe u

end ReturnAt

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
