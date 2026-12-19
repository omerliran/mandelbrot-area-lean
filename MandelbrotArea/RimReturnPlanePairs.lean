module

public import MandelbrotArea.RimReturnPlaneNatural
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
# Finite boundary values and compact exclusion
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
@[expose] public def Pair (U : Set ℂ) (f : ℂ → ℂ) (x y : ℂ) :=
  (x,y) ∈ closure ((fun z ↦ (z,f z)) '' U)

public lemma Pair.hit (h : Pair U f x y) (p : S ∈ 𝓝 x) (q : D ∈ 𝓝 y) :
    ∃ z ∈ U, z ∈ S ∧ f z ∈ D := by
  obtain ⟨r,t,j⟩ := Metric.mem_nhds_iff.mp p
  obtain ⟨R,s,k⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨_,⟨z,m,rfl⟩,w⟩ := Metric.mem_closure_iff.mp h (min r R) (lt_min t s)
  rw [Prod.dist_eq] at w
  exact ⟨z,m,j (mem_ball'.mpr ((le_max_left _ _).trans_lt (w.trans_le (min_le_left _ _)))),
    k (mem_ball'.mpr ((le_max_right _ _).trans_lt (w.trans_le (min_le_right _ _))))⟩

public lemma Pair.avoid (k : IsCompact S) (n : ∀ y ∈ S, ¬Pair U f x y) :
    ∀ᶠ z in 𝓝 x, z ∈ U → f z ∉ S := by
  have j : {x} ×ˢ S ⊆ (closure ((fun z ↦ (z,f z)) '' U))ᶜ := by
    rintro ⟨u,v⟩ ⟨rfl : u = x,m⟩
    exact n _ m
  obtain ⟨W,O,g,_,b,d,c⟩ := generalized_tube_lemma isCompact_singleton k
    isClosed_closure.isOpen_compl j
  filter_upwards [g.mem_nhds (b (mem_singleton x))] with z e h l
  exact c (show (z,f z) ∈ W ×ˢ O from ⟨e,d l⟩) (subset_closure ⟨z,h,rfl⟩)

public lemma Pair.of_eq (s : S ⊆ U) (e : EqOn f g S)
    (m : x ∈ closure S) (q : ContinuousAt g x) : Pair U f x (g x) := by
  apply closure_mono (show (fun z ↦ (z,g z)) '' S ⊆ (fun z ↦ (z,f z)) '' U from ?_)
  · exact mem_closure_image (f:=fun z ↦ (z,g z)) (continuousAt_id.prodMk_nhds q) m
  · rintro _ ⟨z,u,rfl⟩
    exact ⟨z,s u,Prod.ext rfl (e u)⟩

public structure Flow (U : Set ℂ) (f H : ℂ → ℂ) (a : ℂ) : Prop where
  op : IsOpen U
  hol : AnalyticOnNhd ℂ f U
  entire : AnalyticOnNhd ℂ H univ
  nonzero : H ≠ 0
  scale : a ≠ 0
  balance : ∀ z ∈ U, (deriv f z)^2*H (f z) = a*H z

public lemma Flow.change (p : Flow U f H a) (c₁ : Coordinate (fun t ↦ a*H t) φ x S)
    (c₂ : Coordinate H ψ y D) (j : w ∈ U) (i : w ∈ S) (k : f w ∈ D) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ᶠ z in 𝓝 w, ψ (f z) = b*(φ z-φ w) + ψ (f w) := by
  refine rigid ((c₂.ana _ k).comp (p.hol w j)) (c₁.ana w i)
    (c₁.inj.deriv_ne_zero c₁.op i (c₁.ana _ i)) ?_
  filter_upwards [c₁.op.mem_nhds i,p.op.mem_nhds j,
    (p.hol _ j).continuousAt.eventually (c₂.op.eventually_mem k)] with z e m l
  change deriv (ψ ∘ f) z ^ 2 = _
  rw [deriv_comp z (c₂.ana _ l).differentiableAt (p.hol _ m).differentiableAt,
    mul_pow,c₂.slope _ l,c₁.slope _ e,mul_comm,p.balance _ m]

public lemma lift_image (o : IsOpen S) (g : AnalyticOnNhd ℂ f S) (i : InjOn f S) :
    AnalyticOnNhd ℂ (invFunOn f S) (f '' S) ∧ InjOn (invFunOn f S) (f '' S) := by
  constructor
  · rintro _ ⟨z,m,rfl⟩
    exact inverse_analytic o i m (g _ m)
  · intro u j v k e
    exact (invFunOn_pos j).2.symm.trans ((congrArg f e).trans (invFunOn_pos k).2)

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
