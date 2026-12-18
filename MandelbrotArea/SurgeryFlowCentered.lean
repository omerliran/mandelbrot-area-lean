module

public import MandelbrotArea.SurgeryFlowSchwarz
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Distortion at any mark measured by pseudohyperbolic distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public lemma conjugate (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (t : ‖z‖ < 1) (u : ‖x‖ < 1) (v : ‖y‖ < 1) :
    gain (mobius y ∘ f ∘ mobius x) z = gain f (mobius x z) := by
  have k := mem_ball_zero_iff.mpr t
  have j := mapsTo_mobius u k
  have d := mobius_analytic u _ k
  have l := a _ j
  have h := mem_ball_zero_iff.mp (m j)
  rw [chain (g:=f ∘ mobius x) (mobius_analytic v _ (m j)) (l.comp d) h,
    comp_apply,mobius_gain v h,one_mul,chain l d (mem_ball_zero_iff.mp j),mobius_gain u t,mul_one]

public theorem centered (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk Renorm.disk)
    (u : ‖x‖ < 1) (v : ‖z‖ < 1) :
    (1-‖mobius x z‖)^2 * (1-gain f z) ≤ 8*(1-gain f x) := by
  have h := mem_ball_zero_iff.mp (m (mem_ball_zero_iff.mpr u))
  let g := mobius (f x) ∘ f ∘ mobius x
  have b : AnalyticOnNhd ℂ g Renorm.disk := fun _ e ↦
    (mobius_analytic h _ (m (mapsTo_mobius u e))).comp (f:=f ∘ mobius x)
      ((a _ (mapsTo_mobius u e)).comp (mobius_analytic u _ e))
  have l : MapsTo g Renorm.disk Renorm.disk := (mapsTo_mobius h).comp (m.comp (mapsTo_mobius u))
  have j : g 0 = 0 := by simp [g]
  have s := strength b l j (norm_mobius_lt_one u v)
  rw [← at_zero g j] at s
  unfold g at s
  rwa [conjugate a m (norm_mobius_lt_one u v) u h,mobius_mobius u v,
    conjugate a m (show ‖(0:ℂ)‖ < 1 by simp) u h,mobius_zero] at s

end Flow

end
end MandelbrotArea.Periods.Surgery
