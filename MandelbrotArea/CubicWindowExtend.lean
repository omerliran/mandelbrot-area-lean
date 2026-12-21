module

public import MandelbrotArea.CubicWindowReach
public import MandelbrotArea.RimReturnPlaneDuoLonger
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

/-!
# A later shielded endpoint at any fixed number of additional lags
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace WindowLaw

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}


open Ordered Ordered.Flatness

private lemma spacing_length (I : i ≤ k) (h : k < i+N*(j-i)) (m : ℕ) :
    k + m*(k+1-i) ≤ i + ((m+1)*N)*(j-i) := by
  have E := Nat.mul_le_mul_left m (by omega : k+1-i ≤ N*(j-i))
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
  omega

/-- End the orbit at a visit comparable to the original horizon,
after any prescribed fixed number of further time intervals. -/
public theorem extend (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) :
    ∃ A C d : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ 0 < d ∧
      ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B →
        Revisit c k i j T η d →
        ∃ l ≥ k + m*(k+1-i), Shielded c l C ∧
          ‖critical l c‖ ≤ (T+1)*‖critical k c‖ ∧ ‖critical k c‖ ≤ A*‖critical l c‖ := by
  obtain ⟨A,g,F⟩ := Surgery.FlightWindow.source b
  obtain ⟨L,y,Y⟩ := Revisit.lag_clear b t e
  obtain ⟨r,N,p,G⟩ := Revisit.fixed_spacing b t e
  let P := (m+1)*N
  have v := one_pos.trans_le g
  have u := one_pos.trans_le t
  have z := one_pos.trans y
  let w := min (1/A) (η/(16*T*A))
  have q : 0 < w := by unfold w; positivity
  let K := (1+8*T/w)^P
  have o : 0 < K := by unfold K; positivity
  let d := min r (min (w/(16*K)) (1/L^(P+1)))
  have a : 0 < d := by unfold d; positivity
  have X : 16*(K*d) ≤ w := by
    linarith only [(le_div_iff₀ (show 0 < 16*K by positivity)).mp
      (show d ≤ w/(16*K) from (min_le_right ..).trans (min_le_left ..))]
  have U : L^(P+1)*d ≤ 1 := (le_div_iff₀' (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨2*A,(T+1)^2*L^(P+1),d,by linarith,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ y.le),a,?_⟩
  intro c k i j s h J
  let l := i + P*(j-i)
  have D := J.first.le.trans J.last
  have W : k + m*(k+1-i) ≤ l := spacing_length D (G s h J a (min_le_left ..)) m
  have Ω := F s h (norm_nonneg _)
  have H := Revisit.repeat_gap (m:=P) Ω t q (min_le_right ..) J a X
  change dist (Moment.point c k l) (Moment.point c k i) ≤ K*d at H
  have B₁ : w ≤ 1/A := min_le_left ..
  have B₂ : 1/A ≤ 1 := one_div_le_one_div_of_le one_pos g |>.trans (by norm_num)
  have S : ‖Moment.point c k l‖ ≤ T+1 := by
    rw [dist_eq_norm] at H
    linarith only [J.bounded,X,H,B₁,B₂,norm_sub_norm_le (Moment.point c k l) (Moment.point c k i)]
  have E : 1/(2*A) ≤ ‖Moment.point c k l‖ := by
    rw [dist_comm,dist_eq_norm] at H
    rw [show 1/(2*A) = (1/A)/2 by ring]
    linarith only [Moment.inner Ω D,X,H,B₁,q,
      norm_sub_norm_le (Moment.point c k i) (Moment.point c k l)]
  rw [Moment.point,norm_div,div_le_iff₀ Ω.pos] at S
  rw [Moment.point,norm_div,div_le_div_iff₀ (by positivity) Ω.pos,one_mul,mul_comm] at E
  have Z := Y s h J U
  have V := Revisit.earlier_disk Z (Nat.add_le_add_right D (P*(j-i))) Z.pos le_rfl
  exact ⟨l,W,Revisit.later_shield (Revisit.shield_of_disk V (by positivity)) S,S,E⟩
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
