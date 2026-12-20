module

public import MandelbrotArea.RimReturnPlaneOrderedWholeDisk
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
# The simultaneous return obstruction outside all identity germs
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

/-- A compact connected subset of failures, with no time margin. -/
public theorem residual_continuum (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ S ⊆ residual (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial := by
  have f : ¬IsTotallyDisconnected (residual (L:Filter ι) c κ₀) := by
    intro g
    exact h (residual_coverage L s b t p w g)
  obtain ⟨S,i,j,x,u,y,v,n⟩ : ∃ S ⊆ residual (L:Filter ι) c κ₀, IsPreconnected S ∧ S.Nontrivial := by
    by_contra z
    exact f (fun S i j x u y v ↦ Classical.byContradiction fun m ↦ z ⟨S,i,j,x,u,y,v,m⟩)
  let U := (places (L:Filter ι) c κ₀ ∪ reversible (L:Filter ι) c κ₀)ᶜ
  have H : IsClosed U := ((places_open _ _ s).union (reversible_open L s _)).isClosed_compl
  by_contra f
  apply n
  apply loose_separated H S _ j u v
  intro z a
  obtain ⟨r,r₀,K⟩ := nhds_basis_closedBall.mem_iff.mp (domain_open.mem_nhds (i a).1)
  refine ⟨(i a).2,ball z r,isOpen_ball,mem_ball_self r₀,?_⟩
  intro J m g x₀ d y₀ t
  by_contra F
  have A := closure_minimal (m.trans (inter_subset_inter_right _ ball_subset_closedBall))
    (H.inter isClosed_closedBall)
  apply f
  exact ⟨closure J,fun _ w ↦ ⟨K (A w).2,(A w).1⟩,
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure (A.trans inter_subset_right),
    ⟨⟨x₀,subset_closure d⟩,g.closure⟩,x₀,subset_closure d,y₀,subset_closure t,F⟩


/-- The connected obstruction can be chosen outside every identity
germ while requiring simultaneous returns from entire disks. -/
public theorem uniform_repetition (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ S ⊆ residual (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial ∧
      ∀ o ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r → ∀ M : ℕ,
        ∀ᶠ i in (L:Filter ι), frequent_disk c (critical (κ₀ i) c) o d M := by
  obtain ⟨S,j,k,f,n⟩ := residual_continuum L s h b t p w
  obtain ⟨θ,_,_,y,_,_,a⟩ := trial_focus L s b t p w
  refine ⟨S,j,k,f,n,?_⟩
  intro o g
  exact all_points L s b (by linarith : 1 ≤ T+1) y a.fine
    ⟨(j g).1, fun l ↦ (j g).2 (Or.inl l)⟩

/-- To establish coverage it suffices, in every continuum, to find
arbitrarily small disks admitting one point with a bounded number of
forward visits through its first hit of zero. -/
public theorem test_point_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → ∃ o ∈ S, o ∈ reversible (L:Filter ι) c κ₀ ∨
        ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∃ M : ℕ,
          ∃ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
            ∃ x ∈ closedBall (u*o) (‖u‖*d), ∀ n : ℕ,
              (look c (u*o) x n (2*(‖u‖*d))).card ≤ M) : Ample c := by
  by_contra g
  obtain ⟨S,j,k,f,n,Y⟩ := uniform_repetition L s g b t p w
  obtain ⟨o,a,v⟩ := h S (j.trans sdiff_subset) k f n
  obtain ⟨r,q,F⟩ := Y o a
  obtain ⟨d,u,m,M,G⟩ := v.resolve_left (fun l ↦ (j a).2 (Or.inr l)) _ q
  obtain ⟨_,⟨x,w,H⟩,n,E⟩ := (G.and_eventually (F _ u m M)).exists
  exact (E x w).not_ge (H n)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
