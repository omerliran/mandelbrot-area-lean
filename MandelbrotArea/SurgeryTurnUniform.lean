module

public import MandelbrotArea.SurgeryTurnPattern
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
# A uniform angular loss along every postcritical orbit segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
namespace TurningGap
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- With q fixed, one loss and one horizon work at every base point
and for every system of q directions. -/
public theorem uniform_loss (s : InfiniteReturns c) (g : 0 < q) :
    ∃ m : ℕ, ∃ ε > (0:ℝ), ∀ x ∈ orbitSet c, ∀ u, Pattern q u →
      ∃ i < m, ε ≤ loss (point c x i * conj (u i)) := by
  by_contra! h
  choose X l U b w using fun m ↦ h m (1/((m:ℝ)+1)) (by positivity)
  obtain ⟨⟨x,v⟩,⟨y,f⟩,σ,K,a⟩ :=
    ((orbitSet_compact s).prod (pattern_compact q)).tendsto_subseq
      (x:=fun n ↦ (X n,U n)) (fun n ↦ ⟨l n,b n⟩)
  change Pattern q v at f
  apply no_rays s y g f.unit f.repeats
  intro i
  have D : Tendsto (fun n ↦ loss (point c (X (σ n)) i * conj (U (σ n) i))) atTop
      (𝓝 (loss (point c x i * conj (v i)))) := by
    have F : Tendsto (fun n ↦ X (σ n)) atTop (𝓝 x) := (continuous_fst.tendsto (x,v)).comp a
    have D : Tendsto (fun n ↦ U (σ n)) atTop (𝓝 v) := (continuous_snd.tendsto (x,v)).comp a
    have G : Tendsto (fun n ↦ conj (U (σ n) i)) atTop (𝓝 (conj (v i))) :=
      (Complex.continuous_conj.tendsto (v i)).comp (tendsto_pi_nhds.mp D i)
    exact (loss_cont.tendsto _).comp ((((cont_point c i).tendsto _).comp F).mul G)
  apply aligned (f.unit i)
  refine le_antisymm (le_of_tendsto_of_tendsto D
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp K.tendsto_atTop) ?_) (loss_nonneg _)
  filter_upwards [K.tendsto_atTop.eventually (eventually_gt_atTop i)] with n z
  exact (w (σ n) i z).le
end TurningGap
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
