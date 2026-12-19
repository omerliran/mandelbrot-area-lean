module

public import MandelbrotArea.RimReturnPlanePostCircle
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
# Boundary pairs over a postcritical gap force local boundedness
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
public lemma Flow.controlled (p : Flow U f H a) (q : Pair U f x y) (m : H y ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ε : ℝ, 0 < r → 0 < ε →
      ∃ z ∈ U, dist x z < r ∧ dist (f z) y < ε ∧ ‖deriv f z‖ < K := by
  let T (d : ℂ × ℂ) := ‖a*H d.1/H d.2‖
  have t₁ : ContinuousAt (fun d : ℂ × ℂ ↦ H d.1) (x,y) :=
    (p.entire x (mem_univ _)).continuousAt.comp continuousAt_fst
  have t₂ : ContinuousAt (fun d : ℂ × ℂ ↦ H d.2) (x,y) :=
    (p.entire y (mem_univ _)).continuousAt.comp continuousAt_snd
  have c : ContinuousAt T (x,y) := ((t₁.const_mul a).div t₂ m).norm
  have t : 0 ≤ T (x,y) := norm_nonneg _
  refine ⟨T (x,y)+2,by positivity,?_⟩
  intro r ε b g
  have E : ∀ᶠ d in 𝓝 (x,y), dist x d.1 < r ∧ dist d.2 y < ε ∧ H d.2 ≠ 0 ∧
      T d < T (x,y)+1 := by
    exact ((continuous_const.dist continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by simpa using b))).and
      (((continuous_snd.dist continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using g))).and
          ((t₂.eventually_ne m).and (c.eventually (gt_mem_nhds (lt_add_one _)))))
  obtain ⟨_,⟨z,u,rfl⟩,e,v,d,l⟩ := ((mem_closure_iff_frequently.mp q).and_eventually E).exists
  refine ⟨z,u,e,v,?_⟩
  have F : ‖deriv f z‖^2 = T (z,f z) := by
    rw [← norm_pow,show (deriv f z)^2 = a*H z/H (f z) from (eq_div_iff d).mpr (p.balance z u)]
  change T (z,f z) < _ at l
  nlinarith only [F,l,sq_nonneg (‖deriv f z‖-1)]

public lemma capture (s : InfiniteReturns c) (t : ∀ i, ν₀ i ≤ κ₀ i)
    (e : 0 < ε) (b : 0 < K)
    (g : ∀ᶠ i in l, ∀ j ≤ κ₀ i, ε ≤ dist (critical j c/critical (κ₀ i) c) y)
    (m : z ∈ sheet l (returns c κ₀ ν₀))
    (f₁ : Regular l (returns c κ₀ ν₀) f z)
    (f₂ : Regular l (deriv ∘ returns c κ₀ ν₀) (deriv f) z)
    (d : dist (f z) y < ε/2) (w : ‖deriv f z‖ < K) :
    ball z (ε/2/(4*K)) ⊆ sheet l (returns c κ₀ ν₀) := by
  have V := f₁.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  have J := f₂.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  apply sheet_reach (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) m
  apply BoundedOn.inside _ isOpen_ball
  refine ⟨ε+‖y‖,?_⟩
  filter_upwards [g,(V.dist tendsto_const_nhds).eventually (gt_mem_nhds d),
    J.norm.eventually (gt_mem_nhds w)] with i G P Q x l
  let F := returns c κ₀ ν₀ i
  change dist (F z) y < ε/2 at P
  have R : ∀ j ≤ κ₀ i, ε/2 ≤ dist (critical j c/critical (κ₀ i) c) (F z) := by
    intro j r
    linarith only [G _ r,P,dist_triangle (critical j c/critical (κ₀ i) c) (F z) y]
  have L : dist (F x) (F z) < ε/2 := return_disk s (t i) (half_pos e) b (le_of_lt Q) R l
  change ‖F x‖ ≤ _
  have A := dist_triangle (F x) y 0
  rw [dist_zero_right,dist_zero_right] at A
  linarith only [L,P,A,dist_triangle (F x) (F z) y]

public theorem sheet_clear (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) (t : ∀ i, ν₀ i ≤ κ₀ i)
    (p : Flow (sheet (L:Filter ι) (returns c κ₀ ν₀)) f H a)
    (v : ∀ z ∈ sheet (L:Filter ι) (returns c κ₀ ν₀),
      Regular (L:Filter ι) (returns c κ₀ ν₀) f z ∧
      Regular (L:Filter ι) (deriv ∘ returns c κ₀ ν₀) (deriv f) z) :
    Clear (sheet (L:Filter ι) (returns c κ₀ ν₀)) f := by
  intro y δ d
  obtain ⟨R,r,k⟩ := p.isolated y
  obtain ⟨ρ,q,C⟩ := exists_between (show 0 < min δ R/2 by positivity)
  obtain ⟨σ,w,ε,e,g⟩ := post_circle L y s b h q
  have j := q.trans_le w.1
  have u := w.2.trans_lt (show 2*ρ < min δ R by linarith only [C])
  refine ⟨σ,j,(lt_min_iff.mp u).1,?_⟩
  intro x _ n w l P
  have E := mem_sphere.mp l
  have D : H w ≠ 0 := k _ (mem_closedBall.mpr (E.trans_le (lt_min_iff.mp u).2.le))
    (dist_pos.mp (E.symm ▸ j))
  obtain ⟨K,a,T⟩ := p.controlled P D
  obtain ⟨z,m,c,F,G⟩ := T (ε/2/(4*K)) (ε/2) (by positivity) (half_pos e)
  exact n (capture s t e a (g.mono (fun _ r ↦ r w l)) m (v z m).1 (v z m).2 F G
    (mem_ball.mpr c))

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
