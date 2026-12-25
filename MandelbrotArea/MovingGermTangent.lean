module

public import MandelbrotArea.MovingGermVertical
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
# A uniform linearization with a moving lower endpoint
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

open Asymptotics in
/-- Compare a vertical increment to its linearization at the central
point. Its moving lower endpoint need only be continuous. -/
public lemma remainder
    (d : ∀ᶠ p : ℂ × ℂ in 𝓝 (a,x), ContinuousAt (uncurry F) p ∧
      AnalyticAt ℂ (F p.1) p.2)
    (v : ContinuousAt f a) (z : f a = x) :
    (fun p : ℂ × ℂ ↦ F p.1 p.2 - F p.1 (f p.1) -
      deriv (F a) x * (p.2 - f p.1)) =o[𝓝 (a,x)]
      (fun p : ℂ × ℂ ↦ p.2 - f p.1) := by
  rw [isLittleO_iff]
  intro ε l
  let D := deriv (F a) x
  have b := (vertical d).eventually (ball_mem_nhds _ l)
  obtain ⟨U,u,V,w,g⟩ := mem_nhds_prod_iff.mp (d.and b)
  obtain ⟨r,t,k⟩ := Metric.mem_nhds_iff.mp w
  have q : ∀ᶠ c in 𝓝 a, f c ∈ ball x r :=
    v.eventually (by rw [← z];exact ball_mem_nhds _ t)
  filter_upwards [continuousAt_fst.preimage_mem_nhds u,continuousAt_fst.eventually q,
    continuousAt_snd.preimage_mem_nhds (ball_mem_nhds x t)] with p i j m
  let A := fun y ↦ F p.1 y - D * y
  have B (y) (h : y ∈ ball x r) :
      HasDerivAt A (deriv (F p.1) y - D) y ∧ ‖deriv (F p.1) y - D‖ ≤ ε := by
    obtain ⟨s,n⟩ := g (show (p.1,y) ∈ U ×ˢ V from ⟨i,k h⟩)
    have a₀ : AnalyticAt ℂ (F p.1) y := s.2
    refine ⟨a₀.differentiableAt.hasDerivAt.sub ?_,(mem_ball_zero_iff.mp ?_).le⟩
    · simpa using (hasDerivAt_id' y).const_mul D
    · rw [mem_ball_zero_iff,← dist_eq_norm]
      exact mem_ball.mp n
  have h := (convex_ball x r).norm_image_sub_le_of_norm_deriv_le (f:=A)
    (fun y h ↦ (B y h).1.differentiableAt)
    (fun y h ↦ by rw [(B y h).1.deriv];exact (B y h).2) j m
  rw [show F p.1 p.2 - F p.1 (f p.1) - D * (p.2 - f p.1) =
    A p.2 - A (f p.1) from by unfold A;ring]
  exact h

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle
