module

public import MandelbrotArea.SurgeryLocalProductRecenter
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Transport through a branch half as wide
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking

public theorem midpoint (G : Pullback c y n R g) (F : Pullback c z n (R/2) f)
    (l : v ∈ disk) (h : g v = f 0) :
    dist (g 0) (f 0) * ‖mulAt c (f 0) n‖ ≤ 10000*R := by
  have x : ‖v/2‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right (mem_ball_zero_iff.mp l).le (by norm_num)
  have y : ‖v/2-v‖ ≤ 1/2 := by
    rwa [show v/2-v = -(v/2) by ring,norm_neg]
  have H := recenter G l
  have j : (fun w ↦ g ((v+w)/2)) v = f 0 := by
    dsimp
    rwa [show (v+v)/2 = v by ring]
  have b := Cascade.overlap H F l j
    (mem_ball_zero_iff.mpr (by linarith only [x] : ‖v/2‖ < 1))
    (mem_ball_zero_iff.mpr (by linarith only [y]))
  have u := Cascade.midpoint H F l j
  obtain ⟨a,_,p⟩ := Cascade.half G x
  obtain ⟨_,_,q⟩ := Cascade.half H x
  obtain ⟨_,e,_⟩ := Cascade.half F y
  rw [← b] at e
  simp only [add_zero] at q u
  have t : ‖mulAt c (f 0) n‖ ≤ 4096*‖mulAt c (g 0) n‖ := by linarith only [e,q,p]
  have r : dist (g 0) (f 0) ≤ 2*‖deriv g 0‖ + dist (g (v/2)) (f 0) :=
    (dist_triangle _ (g (v/2)) _).trans (by rw [dist_comm (g 0)] ; gcongr)
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg (mulAt c (f 0) n)),
    mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0)),
    G.slope Charts.center_mem,u,G.pos]

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
