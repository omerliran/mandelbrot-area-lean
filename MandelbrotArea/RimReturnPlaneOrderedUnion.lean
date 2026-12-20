module

public import MandelbrotArea.RimReturnPlaneOrderedCommuting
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
# The open set of all identity germs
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

open Continuation

/-- A local return to the identity for some sequence of durations.
Neighboring points need not use the same sequence. -/
@[expose] public def reversible (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  {o : ℂ | ∃ τ : ι → ℕ, IdentityAt l c κ₀ τ o}

public lemma reversible_open (L : Ultrafilter ι) (s : InfiniteReturns c) (κ₀ : ι → ℕ) :
    IsOpen (reversible (L:Filter ι) c κ₀) := by
  apply Metric.isOpen_iff.mpr
  rintro o ⟨τ,r,A,p,u,G,g,t⟩
  exact ⟨r/32,by positivity,fun _ m ↦ ⟨τ,spread_disk L s p p u g t m⟩⟩

namespace Uniform

open Continuation

public lemma transfer (L : Ultrafilter ι) (s : InfiniteReturns c)
    (e : o ∈ places (L:Filter ι) c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ τ₁, ∀ x ∈ ball o r, ∀ y ∈ ball o r,
      IdentityAt (L:Filter ι) c κ₀ τ₁ x → IdentityAt (L:Filter ι) c κ₀ τ₁ y := by
  obtain ⟨d,p,f⟩ := e.2
  refine ⟨d/128,by positivity,?_⟩
  rintro τ₁ x u y v ⟨r,a,b,m,G,g,t⟩
  have q := mem_ball.mp u
  have E : ∀ᶠ i in (L:Filter ι), ∃ H : ℂ → ℂ,
      let U := critical (κ₀ i) c
      Lift c H (U*x) (τ₁ i) (‖U‖*d) ∧ H (U*x) = G i (U*x) := by
    filter_upwards [g,f a m,(t x (mem_ball_self b)).eventually
      (ball_mem_nhds x (half_pos p))] with i z j K
    let U := critical (κ₀ i) c
    have n : U ≠ 0 := s.no_center _
    have N := norm_pos_iff.mpr n
    have Y := mem_ball.mp K
    rw [Plane.shifted n,div_lt_iff₀ N,mul_comm (d/2)] at Y
    have A : G i (U*x) ∈ closedBall (U*o) (‖U‖*d) := by
      apply mem_closedBall.mpr
      apply (dist_triangle _ (U*x) _).trans
      rw [Continuation.dilate]
      apply (add_le_add_left Y.le _).trans
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) N.le
    have B : (quad c)^[τ₁ i] (G i (U*x)) ∈ closedBall (U*o) (‖U‖*d) := by
      rw [z.1.base,mem_closedBall,Continuation.dilate]
      exact mul_le_mul_of_nonneg_left (by linarith) N.le
    have H := j _ _ z.1.pos A B z.2
    rw [z.1.base] at H
    exact H
  obtain ⟨H,J⟩ := Continuation.select E
  have Z : y ∈ ball x (d/32) := mem_ball.mpr (by
    linarith [dist_triangle y o x,dist_comm o x,mem_ball.mp v])
  apply spread_disk L s (lt_min p b) p m (G₀:=H) _ _ Z
  swap
  · intro z k
    apply (t z (ball_subset_ball (min_le_right d r) k)).congr'
    filter_upwards [g,J] with i F T
    have j := norm_pos_iff.mpr (s.no_center (κ₀ i))
    have A := agree (mul_pos j (lt_min p b))
      (mul_le_mul_of_nonneg_left (min_le_right d r) j.le)
      (mul_le_mul_of_nonneg_left (min_le_left d r) j.le) F.1 T.1 T.2.symm
    exact congrArg (· / critical (κ₀ i) c) (A (Continuation.expand (s.no_center _) k))
  filter_upwards [g,J] with i F T
  exact ⟨T.1,by rw [T.2];exact F.2⟩


end Uniform

/-- On any connected open region where each point either lifts or
supports an identity germ, existence of an identity germ is constant. -/
public theorem constant_on (L : Ultrafilter ι) (s : InfiniteReturns c)
    (a : IsOpen D) (j : IsPreconnected D)
    (i : D ⊆ places (L:Filter ι) c κ₀ ∪ reversible (L:Filter ι) c κ₀)
    (m : (D ∩ reversible (L:Filter ι) c κ₀).Nonempty) :
    D ⊆ reversible (L:Filter ι) c κ₀ := by
  let P := reversible (L:Filter ι) c κ₀
  have w : IsOpen (D \ P) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨g,e⟩
    have v := (i g).resolve_right e
    obtain ⟨d,p,K⟩ := Uniform.transfer L s v
    filter_upwards [a.mem_nhds g,ball_mem_nhds x p] with y k t
    refine ⟨k,?_⟩
    rintro ⟨τ,h⟩
    exact e ⟨τ,K τ _ t _ (mem_ball_self p) h⟩
  apply j.subset_left_of_subset_union (reversible_open L s _) w
  · exact disjoint_left.mpr fun _ u g ↦ g.2 u
  · intro x g
    exact (em (x ∈ P)).imp id (fun v ↦ ⟨g,v⟩)
  exact m

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
