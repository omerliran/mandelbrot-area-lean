module

public import MandelbrotArea.RimReturnPlaneMotionEndpoints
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
# One exit neighborhood for every accuracy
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

public lemma Exits.mono (h : Exits l c κ₀ I₀ J₁ r M θ S) (d : θ ≤ ε) (u : S ⊆ U) :
    Exits l c κ₀ I₀ J₁ r M ε U := by
  obtain ⟨n,m,K,p,F⟩ := h
  refine ⟨n,m,K,p,?_⟩
  filter_upwards [F] with v g
  obtain ⟨z,y,w,x,h⟩ := g
  have P := mul_le_mul_of_nonneg_right d (norm_nonneg (critical (κ₀ v) c))
  exact ⟨z,y,⟨w.first.trans P,w.second.trans P,w.inside,w.endpt,w.exit,w.outer⟩,u x,h⟩

public lemma exits_split (L : Ultrafilter ι)
    (h : Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ (S ∪ U)) :
    Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ S ∨ Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ U := by
  obtain ⟨n,m,K,p,F⟩ := h
  let P (V : Set ℂ) (v : ι) := ∃ z y : ℂ,
    Crossing c (κ₀ v) (I₀ v) (J₁ v-I₀ v) n r M θ z y ∧ y/critical (κ₀ v) c ∈ V ∧
    ∃ h : ℕ, 0 < h ∧ h ≤ m*(J₁ v-I₀ v) ∧ (quad c)^[h] y = 0 ∧ ‖mulAt c y h‖ ≤ K
  have X : ∀ᶠ v in (L:Filter ι), P S v ∨ P U v := by
    filter_upwards [F] with v g
    obtain ⟨z,y,w,x,h⟩ := g
    rcases x with x|x
    · exact Or.inl ⟨z,y,w,x,h⟩
    exact Or.inr ⟨z,y,w,x,h⟩
  exact (Ultrafilter.eventually_or.mp X).imp
    (fun g ↦ ⟨n,m,K,p,g⟩) (fun g ↦ ⟨n,m,K,p,g⟩)

/-- All accuracies can use the same small ball of endpoints. -/
public theorem common_exits (L : Ultrafilter ι) (s : IsCompact S) (d₀ : 0 < d)
    (p : 0 < r)
    (h : ∀ θ : ℝ, 0 < θ → θ < r → Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ S) :
    ∃ x : ℂ, ∀ θ : ℝ, 0 < θ → Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ (ball x d) := by
  by_contra g
  push Not at g
  suffices e : ∃ θ : ℝ, 0 < θ ∧ ¬ Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ S by
    obtain ⟨θ,q,k⟩ := e
    exact k ((h _ (lt_min q (half_pos p)) ((min_le_right ..).trans_lt
      (half_lt_self p))).mono (min_le_left ..) (Subset.refl _))
  apply s.induction_on (p:=fun V ↦ ∃ θ : ℝ, 0 < θ ∧ ¬ Exits (L:Filter ι) c κ₀ I₀ J₁ r M θ V)
  · refine ⟨1,one_pos,?_⟩
    rintro ⟨n,m,K,_,F⟩
    obtain ⟨v,z,y,_,a,_⟩ := F.exists
    exact a.elim
  · rintro U V u ⟨θ,q,k⟩
    exact ⟨θ,q,fun a ↦ k (a.mono le_rfl u)⟩
  · rintro U V ⟨θ,q,k⟩ ⟨ε,e,j⟩
    refine ⟨_,lt_min q e,fun a ↦ ?_⟩
    rcases exits_split L a with y|y
    · exact k (y.mono (min_le_left ..) (Subset.refl _))
    exact j (y.mono (min_le_right ..) (Subset.refl _))
  intro x _
  exact ⟨ball x d,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ d₀),g x⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
