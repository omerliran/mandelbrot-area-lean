module

public import MandelbrotArea.RimReturnPlaneFlightTrials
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
# A fixed interval of limiting radial distances witnessed by deep late posts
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
variable {β₀ : ℕ → ℂ}

variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

@[expose] public def DenseAt (c : ℂ) (k : ℕ) (x : ℂ) (r t A ε : ℝ) :=
  ∀ a ∈ Icc r (r+t), ∃ i : ℕ, After c k A i ∧
    |dist (critical i c / critical k c) x - a| < ε

public theorem obstruction (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < R) (w : VisitsSlow c B T R N Q) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ A ≥ B, ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, Q k ∧ Trial c B T R N ε k ∧ ∃ x : ℂ, ∃ r : ℝ,
        0 ≤ r ∧ ‖x‖+r ≤ 1/d ∧ DenseAt c k x r d A ε := by
  have u : ¬Sparse c B (fun ε k ↦ Q k ∧ Trial c B T R N ε k) :=
    fun h ↦ v (sparse_coverage s b t p w h)
  unfold Sparse TailAt at u
  push Not at u
  obtain ⟨d,g,a,h⟩ := u
  refine ⟨d,g,a,?_⟩
  intro A m ε e
  obtain ⟨k,⟨y,z⟩,x,r,i,j,H⟩ := h A m ε e
  exact ⟨k,y,z,x,r,i,j,H⟩

public lemma DenseAt.transfer {r₀ : ℝ} (H : DenseAt c k x r d A ε)
    (l : M ≤ A) (m : dist x y < ε) (u : dist r r₀ < ε) (e : 3*ε ≤ δ) :
    DenseAt c k y r₀ d M δ := by
  intro a g
  obtain ⟨i,⟨j,v,h,z,f,J⟩,P⟩ := H (a+(r-r₀))
    ⟨by linarith only [g.1],by linarith only [g.2]⟩
  refine ⟨i,⟨j,v,h,z,f,lt_of_le_of_lt (mul_le_mul_of_nonneg_right l dist_nonneg) J⟩,?_⟩
  rw [Real.dist_eq,abs_lt] at u
  rw [abs_lt] at P ⊢
  let o := critical i c/critical k c
  have V := dist_triangle o x y
  have W := dist_triangle o y x
  rw [dist_comm y x] at W
  constructor <;> linarith only [V,W,u.1,u.2,P.1,P.2,e,m]

/-- The center, both endpoints and the width are fixed before
the preimage depth and approximation error are chosen. -/
@[expose] public def Screen (c : ℂ) (S₀ : ℝ → ℕ → Prop) :=
  ∃ x : ℂ, ∃ r d : ℝ, 0 ≤ r ∧ 0 < d ∧ d ≤ 1 ∧ ‖x‖+r ≤ 1/d ∧
    ∀ A : ℝ, ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, S₀ ε k ∧ DenseAt c k x r d A ε

public theorem screen (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < R) (w : VisitsSlow c B T R N Q) :
    Screen c (fun ε k ↦ Q k ∧ Trial c B T R N ε k) := by
  obtain ⟨d,y,a,F⟩ := obstruction s v b t p w
  let u := fun n : ℝ ↦ max n B
  have u₀ (n) : 0 < u n := (one_pos.trans_le b).trans_le (le_max_right _ _)
  let L := Ultrafilter.of (atTop:Filter ℝ)
  have Y : Tendsto u (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun n ↦ le_max_left n B) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  have U : Tendsto (fun n ↦ 1/u n) (L:Filter ℝ) (𝓝 0) := tendsto_const_nhds.div_atTop Y
  choose k h J X D i j H using fun n ↦ F (u n) (le_max_right _ _) (1/u n)
    (one_div_pos.mpr (u₀ n))
  obtain ⟨x,z⟩ := Univalent.cluster (M:=1/d) L X
    (fun n ↦ by linarith only [i n,j n])
  have P : Icc 0 (1/d) ∈ L.map D := Ultrafilter.mem_map.mpr
    (Eventually.of_forall fun n ↦ ⟨i n,by linarith only [j n,norm_nonneg (X n)]⟩)
  obtain ⟨r,m,g⟩ := isCompact_Icc.ultrafilter_le_nhds' _ P
  rw [Ultrafilter.coe_map] at g
  have q : Tendsto D (L:Filter ℝ) (𝓝 r) := g
  refine ⟨x,r,d,m.1,y,a,le_of_tendsto (z.norm.add q) (Eventually.of_forall j),?_⟩
  intro A ε e
  have e₀ : 0 < ε/3 := by positivity
  obtain ⟨n,o,l,f,G⟩ := ((Y.eventually (eventually_ge_atTop A)).and
    ((U.eventually (ge_mem_nhds e₀)).and ((Metric.tendsto_nhds.mp z _ e₀).and
      (Metric.tendsto_nhds.mp q _ e₀)))).exists
  have H₀ : DenseAt c (k n) (X n) (D n) d (u n) (ε/3) := by
    intro a t
    obtain ⟨i,i₀,i₁⟩ := H n a t
    exact ⟨i,i₀,i₁.trans_le l⟩
  exact ⟨k n,⟨h n,(J n).relax (by linarith only [l,e])⟩,H₀.transfer o f G (by linarith)⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
