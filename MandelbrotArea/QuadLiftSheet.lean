module

public import MandelbrotArea.QuadRatioControl
public import MandelbrotArea.InverseChart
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
# Uniform local analytic inverses over a compact set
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
public structure Sheet (F : ℂ → ℂ) (U : Set ℂ) (x : ℂ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball (F x) r)
  range : MapsTo g (ball (F x) r) U
  left : ∀ᶠ y in 𝓝 x, g (F y) = y
  right : ∀ z ∈ ball (F x) r, F (g z) = z

public lemma Sheet.restrict (h : Sheet F U x r g) (p : t ≤ r) : Sheet F U x t g :=
  ⟨h.analytic.mono (ball_subset_ball p),h.range.mono_left (ball_subset_ball p),h.left,
    fun _ m ↦ h.right _ (ball_subset_ball p m)⟩

public lemma sheets_near (h : U ∈ 𝓝 x) (d : AnalyticAt ℂ F x) (p : deriv F x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in 𝓝 x, ∃ g : ℂ → ℂ, Sheet F U a r g := by
  obtain ⟨g,e,y,b,q⟩ := NeutralCycle.scalar d rfl p
  have m : ∀ᶠ z in 𝓝 (F x), g z ∈ U := e.continuousAt (by rwa [y])
  obtain ⟨r,t,k⟩ := Metric.eventually_nhds_iff.mp ((e.eventually_analyticAt.and m).and q)
  refine ⟨r/2,half_pos t,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr b,
    d.continuousAt.preimage_mem_nhds (ball_mem_nhds (F x) (half_pos t))] with a l v
  have f : ball (F a) (r/2) ⊆ ball (F x) r :=
    ball_subset_ball' (by linarith only [mem_ball.mp (show F a ∈ ball (F x) (r/2) from v)])
  exact ⟨g,fun z hz ↦ (k (mem_ball.mp (f hz))).1.1,fun {z} hz ↦
    (k (mem_ball.mp (f hz))).1.2,l,fun z hz ↦ (k (mem_ball.mp (f hz))).2⟩

public theorem uniform (s : IsCompact S) (d : AnalyticOnNhd ℂ F S)
    (h : ∀ a ∈ S, U ∈ 𝓝 a) (p : ∀ a ∈ S, deriv F a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ S, ∃ g : ℂ → ℂ, Sheet F U a r g := by
  apply s.induction_on (p:=fun V ↦ ∃ r : ℝ, 0 < r ∧ ∀ a ∈ V, ∃ g : ℂ → ℂ, Sheet F U a r g)
  · exact ⟨1,one_pos,fun _ m ↦ False.elim m⟩
  · rintro V W k ⟨r,t,w⟩
    exact ⟨r,t,fun a m ↦ w a (k m)⟩
  · rintro V W ⟨r,u,v⟩ ⟨t,x,y⟩
    refine ⟨min r t,lt_min u x,?_⟩
    rintro a (m|m)
    · obtain ⟨f,z⟩ := v a m
      exact ⟨f,z.restrict (min_le_left _ _)⟩
    obtain ⟨f,z⟩ := y a m
    exact ⟨f,z.restrict (min_le_right _ _)⟩
  intro a m
  obtain ⟨r,t,q⟩ := sheets_near (h a m) (d a m) (p a m)
  exact ⟨{x | ∃ g : ℂ → ℂ, Sheet F U x r g},mem_nhdsWithin_of_mem_nhds q,
    r,t,fun _ u ↦ u⟩

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
