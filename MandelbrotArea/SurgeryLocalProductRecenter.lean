module

public import MandelbrotArea.SurgeryWholeProductCritical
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
# Centering a pullback halfway toward a specified point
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

public lemma recenter (G : Pullback c y n R g) (h : v ∈ disk) :
    Pullback c (y+(R:ℂ)*(v/2)) n (R/2) (fun w ↦ g ((v+w)/2)) := by
  have j (w : ℂ) (m : w ∈ disk) : (v+w)/2 ∈ disk := by
    rw [Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_two]
    linarith only [mem_ball_zero_iff.mp h,mem_ball_zero_iff.mp m,norm_add_le v w]
  refine ⟨half_pos G.pos,?_,?_⟩
  · exact fun w m ↦ (G.ana _ (j w m)).comp (f:=fun x ↦ (v+x)/2)
      ((analyticAt_const.add analyticAt_id).div_const)
  intro w m
  rw [G.solves _ (j w m),Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

public lemma restriction (h : Backward.Inverse c y z n R) (a : 0 < r) (b : r ≤ R) :
    Backward.Inverse c y z n r := by
  obtain ⟨g,G,v⟩ := h
  have p := G.pos
  let q := (r:ℂ)/(R:ℂ)
  have e (w : ℂ) (m : w ∈ disk) : q*w ∈ disk := by
    rw [Renorm.disk,mem_ball_zero_iff,norm_mul]
    apply lt_of_le_of_lt _ (mem_ball_zero_iff.mp m)
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold q
    rwa [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg a.le,
      Real.norm_of_nonneg p.le,div_le_one p]
  refine ⟨fun w ↦ g (q*w),⟨a,fun w m ↦ (G.ana _ (e w m)).comp
    (f:=fun x ↦ q*x) (analyticAt_const.mul analyticAt_id),?_⟩,by simp [v]⟩
  intro w m
  rw [G.solves _ (e w m),← mul_assoc]
  unfold q
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
