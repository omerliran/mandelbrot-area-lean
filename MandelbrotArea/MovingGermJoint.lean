module

public import MandelbrotArea.MovingGermTriple
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Joint continuity in both directions for a full-plane holomorphic motion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

public theorem joint
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ H t z) (ball 0 R))
    (k : ∀ z, H 0 z = z) (u : a ∈ ball (0:ℂ) R) (x : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ H p.1 p.2) (a,x) := by
  obtain ⟨C,b,t⟩ := triples d k u
  have e (z : ℂ) : ContinuousAt (fun p : ℂ × ℂ ↦ H p.1 z) (a,x) :=
    (d z a u).continuousAt.comp_of_eq continuousAt_fst rfl
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have v : ContinuousAt (fun y ↦ C * dist (H a x) (H a y)) x :=
    (continuousAt_const.dist (H a).continuous.continuousAt).const_mul _
  obtain ⟨y,j,h⟩ := (((v.eventually (gt_mem_nhds
    (show C * dist (H a x) (H a x) < ε by simpa using p))).filter_mono
    (nhdsWithin_le_nhds (s:={x}ᶜ))).and self_mem_nhdsWithin).exists
  have r : x ≠ y := fun q ↦ h q.symm
  have m := (((e x).dist (e y)).const_mul C).add ((e x).dist
    (continuousAt_const (y:=H a x)))
  have a₀ : C * dist (H a x) (H a y) + dist (H a x) (H a x) < ε := by
    rwa [dist_self,add_zero]
  filter_upwards [m.eventually (gt_mem_nhds a₀),continuousAt_fst.eventually t,
    continuousAt_snd.eventually (ball_mem_nhds x (dist_pos.mpr r))] with q l g w
  have z := g x q.2 y (by rw [dist_comm x q.2];exact (mem_ball.mp w).le)
  exact lt_of_le_of_lt (dist_triangle _ (H q.1 x) _) ((add_le_add_left
    (by rw [dist_comm];exact z) _).trans_lt l)

public theorem backward
    (d : ∀ z, AnalyticOnNhd ℂ (fun t ↦ H t z) (ball 0 R))
    (k : ∀ z, H 0 z = z) (u : a ∈ ball (0:ℂ) R) (x : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ (H p.1).symm p.2) (a,x) := by
  obtain ⟨C,b,t⟩ := triples d k u
  let z := (H a).symm x
  have e (w : ℂ) : ContinuousAt (fun p : ℂ × ℂ ↦ H p.1 w) (a,x) :=
    (d w a u).continuousAt.comp_of_eq continuousAt_fst rfl
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨y,j,h⟩ := (((isOpen_ball.eventually_mem (mem_ball_self (x:=z) p)).filter_mono
    (nhdsWithin_le_nhds (s:={z}ᶜ))).and self_mem_nhdsWithin).exists
  have r : z ≠ y := fun q ↦ h q.symm
  have l := (((e z).dist continuousAt_snd).const_mul C).eventually_lt
    ((e z).dist (e y)) (by
      change C * dist (H a z) x < dist (H a z) (H a y)
      have n := dist_pos.mpr (show H a z ≠ H a y from fun j ↦ r ((H a).injective j))
      simpa only [z,Homeomorph.apply_symm_apply,dist_self,mul_zero] using n)
  filter_upwards [l,continuousAt_fst.eventually t] with q m g
  change dist ((H q.1).symm q.2) z < ε
  by_contra! w
  have a' := g z y ((H q.1).symm q.2) (by
    rw [dist_comm z y,dist_comm z]
    exact (mem_ball.mp j).le.trans w)
  rw [Homeomorph.apply_symm_apply] at a'
  exact m.not_ge a'

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle
