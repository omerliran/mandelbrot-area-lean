module

public import MandelbrotArea.QuadWindowInject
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
# Continuing the return coordinate through zero
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
@[expose] public def aperture : ℝ := 1/65536

public lemma aperture_pos : 0 < aperture := by unfold aperture; norm_num

public lemma opened (e : period H = n+1) :
    ball (0:ℂ) aperture ⊆ core H n '' ball 0 (1/8192) := by
  have s : ball (0:ℂ) (1/8192) ⊆ disk := ball_subset_ball (by norm_num)
  have k := koebe_quarter' ((core_analytic H n).mono s) (core_inj e)
  rw [core_zero e,core_derivative e,norm_div,norm_one,Complex.norm_two] at k
  exact (ball_subset_ball (by unfold aperture; norm_num)).trans k

@[expose] public def source (H : ↑components) (n : ℕ) : ℂ → ℂ :=
  Dirichlet.g H ∘ invFunOn (core H n) (ball 0 (1/8192))

public lemma source_value (e : period H = n+1) (l : ‖z‖ < 1/8192) :
    source H n (model n (Dirichlet.g H z)) = Dirichlet.g H z := by
  change Dirichlet.g H (invFunOn (core H n) (ball 0 (1/8192)) (core H n z)) = _
  rw [(core_inj e).leftInvOn_invFunOn (mem_ball_zero_iff.mpr l)]

public theorem inner_disk (e : period H = n+1) :
    Disk (model n) (central H).val aperture (source H n) univ := by
  have s : ball (0:ℂ) (1/8192) ⊆ disk := ball_subset_ball (by norm_num)
  have a := core_inj e
  refine ⟨?_,?_,?_,mapsTo_univ _ _⟩
  · have m := source_value e (z:=0) (by norm_num)
    rw [← show core H n 0 = model n (Dirichlet.g H 0) from rfl,core_zero e,chart_zero] at m
    exact m
  · intro z m
    obtain ⟨w,p,rfl⟩ := opened e m
    have y := inverse_analytic isOpen_ball a p (core_analytic H n _ (s p))
    apply AnalyticAt.comp _ y
    rw [a.leftInvOn_invFunOn p]
    exact (Surgery.Approach.univalent H).ana w (s p)
  · intro z m
    obtain ⟨w,p,rfl⟩ := opened e m
    rw [source,comp_apply,a.leftInvOn_invFunOn p]
    rfl

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
