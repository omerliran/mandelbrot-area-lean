module

public import MandelbrotArea.RimReturnPlaneRootFoot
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
# Separation of source disks of deep first entrances
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- The full source disk enters the same central disk for the
first time at the marked time. -/
public lemma DeepHit.occupy (h : DeepHit c x n t) (b : y ∈ ball x (foot c x n t)) :
    EntryAt c y (2*t) n ∧ ∃ g, Lift c g ((quad c)^[n] y) n (4*t) ∧
      g ((quad c)^[n] y) = y ∧ g ((quad c)^[n] x) = x := by
  obtain ⟨g,G,H⟩ := h.inverse
  have p := h.positive
  obtain ⟨k,F⟩ := cover_disk G H (by linarith : t ≤ 256*t)
  have X := mem_ball.mp b
  rw [foot,← div_eq_mul_inv,lt_div_iff₀ k] at X
  obtain ⟨u,v,rfl⟩ := F y (by linarith only [X])
  have Y := mem_ball.mp v
  rw [G.inv _ (ball_subset_ball (by linarith : t ≤ 256*t) v)]
  refine ⟨⟨?_,?_⟩,g,recenter G (by positivity) (by linarith only [p,Y]),rfl,H⟩
  · rw [G.inv _ (ball_subset_ball (by linarith : t ≤ 256*t) v)]
    rw [dist_eq_norm] at Y
    linarith only [h.small,Y,norm_sub_norm_le u ((quad c)^[n] x)]
  intro i a
  have r := (Continuation.near (G.suffix a) (z:=u) (by linarith only [Y,p])).1
  simp only [comp_apply,H] at r
  linarith only [r,h.clear i a]

/-- Overlap forces equal times and equal roots if the two targets
then agree. Different landing times need no condition on the targets. -/
public lemma DeepHit.overlap (h : DeepHit c x n t) (a : DeepHit c z m t)
    (v : y ∈ ball x (foot c x n t)) (w : y ∈ ball z (foot c z m t)) :
    n = m ∧ ((quad c)^[n] x = (quad c)^[m] z → x = z) := by
  obtain ⟨l,f,F,q,j⟩ := h.occupy v
  obtain ⟨k,g,G,r,e⟩ := a.occupy w
  have i := l.unique k
  subst m
  refine ⟨rfl,?_⟩
  intro d
  have E := Continuation.agree F.radius le_rfl le_rfl F G (q.trans r.symm)
  have V : (quad c)^[n] x ∈ ball ((quad c)^[n] y) (4*t) := by
    rw [mem_ball,dist_eq_norm]
    linarith only [norm_sub_le ((quad c)^[n] x) ((quad c)^[n] y),h.small,l.1,h.positive]
  exact j.symm.trans ((E V).trans ((congrArg g d).trans e))
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
