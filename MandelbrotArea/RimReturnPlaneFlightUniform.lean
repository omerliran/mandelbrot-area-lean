module

public import MandelbrotArea.RimReturnPlaneFlightRadius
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
# Short returns are uniformly regular on arbitrarily close circles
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
private lemma arc (p : 0 < δ) (q : 0 < η) (h : t ∈ Icc (δ/2) δ) :
    {r ∈ Icc (δ/2) δ | dist r t < η}.Infinite := by
  let a := max (δ/2) (t-η)
  let b := min δ (t+η)
  have m : a < b := max_lt (lt_min (half_lt_self p) (by linarith only [q,h.1]))
    (lt_min (by linarith only [q,h.2]) (by linarith only [q]))
  apply (Ioo_infinite m).mono
  intro r e
  obtain ⟨u,v⟩ := max_lt_iff.mp e.1
  obtain ⟨i,j⟩ := lt_min_iff.mp e.2
  exact ⟨⟨u.le,i.le⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith only [v,j]⟩

/-- Neither a first-return condition nor a restriction on intermediate
visits is assumed. The radius is independent of the shielded time. -/
public theorem short (s : InfiniteReturns c) (B : ℝ) (p : 0 < δ) (q : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k : ℕ} {x : ℂ} {t : ℝ}, Shielded c k B →
      closedBall x δ ⊆ patch c k (1/δ) → t ∈ Icc (δ/2) δ →
      ∃ b ∈ Icc (δ/2) δ, dist b t < η ∧ ∀ z ∈ sphere x b, Short c k z r := by
  by_contra! V
  let a := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  have y (n : ℕ) : 0 < a n := by unfold a; positivity
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have A : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose k X T h b i g using fun n ↦ V (a n) (y n)
  obtain ⟨x,t⟩ := Univalent.cluster (M:=1/δ) L X (fun n ↦
    (b n (mem_closedBall_self p.le)).1)
  have J : Icc (δ/2) δ ∈ L.map T := Ultrafilter.mem_map.mpr (Eventually.of_forall i)
  obtain ⟨r,R,U⟩ := isCompact_Icc.ultrafilter_le_nhds' _ J
  rw [Ultrafilter.coe_map] at U
  have u : Tendsto T (L:Filter ℕ) (𝓝 r) := U
  have D := distances L s (initial s B) (fun _ _ ↦ Eventually.of_forall h) (show 0 < δ/8 by positivity) x (1/δ)
  apply arc p q R
  apply D.subset
  rintro d ⟨d₀,d₁⟩
  apply radius L s p A y t
  filter_upwards [(tendsto_const_nhds.dist u).eventually (gt_mem_nhds d₁)] with n j
  obtain ⟨z,w,F⟩ := g n d d₀ j
  exact ⟨z,w,room (b n (mem_closedBall.mpr ((mem_sphere.mp w).le.trans d₀.2))),F⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
