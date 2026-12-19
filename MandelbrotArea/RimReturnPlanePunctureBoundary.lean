module

public import MandelbrotArea.RimReturnPlanePunctureNoPair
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
# Extending the sheet past countably many possible singular values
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
public theorem plane (p : SheetMap f U) (o : IsOpen O) (c : (Oᶜ).Countable)
    (u : Fills U) (g : ∀ x ∈ O, x ∉ U → ∀ y, ¬Pair U f x y) : U = univ := by
  obtain ⟨w,m,_⟩ := p.moves
  have K : O ⊆ U := by
    refine (whole c).subset_of_closure_inter_subset p.op
      (by rw [inter_comm]; exact (full c).inter_open_nonempty _ p.op ⟨w,m⟩) ?_
    rintro x ⟨m,h⟩
    by_contra n
    have j : ∀ᶠ z in 𝓝 x, z ∈ U → f z ≠ 0 := by
      filter_upwards [Pair.avoid (isCompact_singleton (x:=(0:ℂ)))
        (fun y _ ↦ g x h n y)] with z d g
      exact fun e ↦ d g (mem_singleton_iff.mpr e)
    have l : ∀ᶠ z in 𝓝 x, z ∈ U → (f z)⁻¹ = 0 := by
      refine p.suppress (φ:=fun z ↦ z⁻¹) o u n h ?_ ?_
      · filter_upwards [j] with z e b
        exact analyticAt_id.fun_inv (e b)
      · intro y s e ε d
        filter_upwards [Pair.avoid (isCompact_closedBall (0:ℂ) ε⁻¹)
          (fun w _ ↦ g y e s w)] with z w i
        rw [norm_inv]
        have T := w i
        rw [mem_closedBall,dist_zero_right,not_le] at T
        exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr d) T) d).mpr T
    obtain ⟨z,v,t⟩ := ((mem_closure_iff_frequently.mp m).and_eventually (j.and l)).exists
    exact inv_ne_zero (t.1 v) (t.2 v)

  apply eq_univ_of_forall
  intro y
  by_contra b
  obtain ⟨x,n,r,t,H⟩ := scattered c o.isClosed_compl (compl_subset_compl.mpr K)
    (show (Uᶜ).Nonempty from ⟨y,b⟩)
  obtain ⟨z,m,v⟩ := u.missing n t
  exact (dist_pos.mp ((mem_sphere.mp m).symm ▸ t)) (H z v (mem_sphere.mp m).le)

public theorem continuation (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) (t : ∀ i, ν₀ i ≤ κ₀ i)
    (p : Law f H (sheet (L:Filter ι) (returns c κ₀ ν₀)) O a)
    (v : ∀ z ∈ sheet (L:Filter ι) (returns c κ₀ ν₀),
      Regular (L:Filter ι) (returns c κ₀ ν₀) f z ∧
      Regular (L:Filter ι) (deriv ∘ returns c κ₀ ν₀) (deriv f) z) :
    Law f H univ O a := by
  have u : Fills (sheet (L:Filter ι) (returns c κ₀ ν₀)) :=
    sheet_fills (l:=(L:Filter ι)) (returns_entire c κ₀ ν₀)
  obtain ⟨E,e,k,r⟩ := countable_pairs L s b h t p v
  have z := plane p.sheetMap p.form.op p.form.small u (no_pair p.sheetMap p.form.op u e k r)
  rwa [z] at p

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
