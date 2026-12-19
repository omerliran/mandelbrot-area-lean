module

public import MandelbrotArea.RimReturnPlaneReachForce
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
# Access to all fixed windows on the same filter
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
namespace Reach

/-- Eventual bounds for a countable exhaustion of windows suffice in
the collision argument. Only finitely many are enforced at each tolerance. -/
public theorem access (l : Filter ι) (c : ℂ) (M : ℝ)
    (g : ∀ n : ℕ, ∃ R : ℝ, 2*max M (n:ℝ) ≤ R ∧
      ∀ᶠ i in l, Estimate c (κ₀ i) (max M (n:ℝ)) R) :
    ∃ V : ℝ → ℕ → Prop, Access c 1 V ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, V ε (κ₀ i) := by
  choose R h H using g
  let V := fun (ε : ℝ) (k : ℕ) ↦ ∀ n : ℕ,
    ε ≤ resolution n → Estimate c k (max M (n:ℝ)) (R n)
  refine ⟨V,⟨fun w v n y ↦ v n (w.trans y),?_⟩,?_⟩
  · intro B P _ _ _ _ y
    obtain ⟨n,q⟩ := exists_nat_gt P
    have j := q.le.trans (le_max_right M (n:ℝ))
    refine ⟨resolution n,R n,resolution_pos _,(mul_le_mul_of_nonneg_left j
      (by norm_num : (0:ℝ) ≤ 2)).trans (h n),?_⟩
    intro k F X w _ _ i a v e f
    exact i n le_rfl a v e (larger (one_pos.trans_le y) j f)
  intro ε p
  obtain ⟨N,z⟩ := eventually_atTop.1 (resolution_lim.eventually (gt_mem_nhds p))
  have u := (eventually_all_finset (p:=fun n i ↦ Estimate c (κ₀ i) (max M (n:ℝ)) (R n))
    (Finset.range N)).mpr (fun n _ ↦ H n)
  exact u.mono fun i b n t ↦ b _ (Finset.mem_range.mpr
    (lt_of_not_ge fun j ↦ (z _ j).not_ge t))

public theorem access_of_no_wall (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B)
    (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (k : IsCompact S) (u : S ⊆ clear (L:Filter ι) c κ₀)
    (w : ¬∃ W, Wall (L:Filter ι) c κ₀ S W) :
    ∃ V : ℝ → ℕ → Prop, Access c 1 V ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι), V ε (κ₀ i) := by
  obtain ⟨M,m,p⟩ := compact_window k u
  apply access _ c M
  intro n
  by_contra j
  exact w (force L s h b v q (m.trans (le_max_left M (n:ℝ)))
    (p.mono fun _ t ↦ t.trans (larger (one_pos.trans_le m) (le_max_left _ _))) j)

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
