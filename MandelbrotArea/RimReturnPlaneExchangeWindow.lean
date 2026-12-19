module

public import MandelbrotArea.RimReturnPlaneExchangeCompact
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
# A uniform seed for local bounds and a moving reference region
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
@[expose] public def patch (c : ℂ) (k : ℕ) (M : ℝ) := Punctured.window c k (k+1) M

public lemma patch_compact (c : ℂ) (k : ℕ) (M : ℝ) : IsCompact (patch c k M) := by
  apply (isCompact_closedBall (0:ℂ) M).of_isClosed_subset
  · have u : patch c k M = {z : ℂ | ‖z‖ ≤ M} ∩ {z | 1/M ≤ ‖z‖} ∩
        ⋂ j < k+1, {z | 1/M ≤ dist (critical j c / critical k c) z} := by
      ext z
      simp only [patch,Punctured.window,Punctured.separated,mem_ofPred_eq,mem_inter_iff,
        mem_iInter,and_assoc]
    rw [u]
    exact ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_norm)).inter (isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_const.dist continuous_id))
  intro z m
  exact mem_closedBall_zero_iff.mpr m.1

public lemma plus (p : 1 ≤ M) (m : x ∈ patch c k M) (t : dist z x ≤ 1/(2*M)) :
    z ∈ patch c k (2*M) := by
  have v := one_pos.trans_le p
  have H : 1/(2*M) + 1/(2*M) = 1/M := by field_simp;ring
  refine ⟨?_,m.2.shrink (by linarith only [t,H])⟩
  rw [dist_eq_norm] at t
  have j : 1/(2*M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [p])
  linarith only [m.1,p,t,j,norm_sub_norm_le z x]

public lemma seed (L : Ultrafilter ι) (p : 1 ≤ M)
    (q : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M), ‖Y i z‖ ≤ 1)
    (t : ∃ᶠ i in (L:Filter ι), ∃ z ∈ patch c (κ₀ i) M, dist z x ≤ 1/(4*M)) :
    x ∈ regularSet (L:Filter ι) Y := by
  have v := one_pos.trans_le p
  refine ⟨ball x (1/(4*M)),ball_mem_nhds _ (by positivity),1,?_⟩
  filter_upwards [q,Ultrafilter.frequently_iff_eventually.mp t] with i b u z m
  obtain ⟨w,e,d⟩ := u
  refine b z (plus p e ?_)
  have j : 1/(4*M)+1/(4*M)=1/(2*M) := by field_simp;ring
  linarith only [mem_ball.mp m,d,j,dist_triangle_right z w x]

public lemma started (L : Ultrafilter ι) (p : 1 ≤ M)
    (q : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M), ‖Y i z‖ ≤ 1)
    (t : ∀ i, V₁ i ∈ patch c (κ₀ i) M) :
    (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1) ∩ regularSet (L:Filter ι) Y).Nonempty := by
  have v := one_pos.trans_le p
  obtain ⟨x,h⟩ := Univalent.cluster L V₁ (fun i ↦ (t i).1)
  refine ⟨x,window_limit (ν₀:=fun i ↦ κ₀ i+1) v h t,seed L p q ?_⟩
  exact ((Metric.tendsto_nhds.mp h _ (show 0 < 1/(4*M) by positivity)).mono
    fun i w ↦ ⟨_,t i,w.le⟩).frequently

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
