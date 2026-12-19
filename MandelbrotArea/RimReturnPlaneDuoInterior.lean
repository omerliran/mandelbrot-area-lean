module

public import MandelbrotArea.RimReturnPlaneDuoLocal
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
# The same unstable germ acts on the new limiting positions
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

/-- Restrict the return to the deep posts when the collision is isolated
in the prefix. Only an arbitrarily small disk may survive. -/
public theorem LocalReturn.restrict_deep (v : LocalReturn U x G R) (p : 0 < ρ)
    (m : ∀ z : ℂ, 0 < dist z x → dist z x ≤ ρ → z ∈ D) (q : x ∉ D) :
    ∃ r : ℝ, r ≤ R ∧ LocalReturn (U ∩ D) x G r := by
  have a := mem_ball_self (x:=(0:ℂ)) v.pos
  have w := (v.analytic _ a).continuousAt
  have b : ball 0 ρ ∈ 𝓝 (G 0) := by rw [v.fixes];exact ball_mem_nhds _ p
  obtain ⟨d,j,F⟩ := Metric.mem_nhds_iff.mp (w.preimage_mem_nhds b)
  have H : ball (0:ℂ) (min R d) ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  refine ⟨min R d,min_le_left _ _,lt_min v.pos j,v.analytic.mono H,v.injective.mono H,
    v.fixes,v.slope,v.unstable,?_⟩
  rintro z ⟨X,Y⟩ E
  have L := E.trans_le (min_le_left _ _)
  refine ⟨v.forward _ X L,m _ ?_ ?_⟩
  · rw [dist_eq_norm,add_sub_cancel_right]
    apply norm_pos_iff.mpr
    intro g
    rw [dist_eq_norm] at L
    have t := v.injective (mem_ball_zero_iff.mpr L) a (g.trans v.fixes.symm)
    exact q ((sub_eq_zero.mp t) ▸ Y)
  have J := E.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at J
  rw [dist_eq_norm,add_sub_cancel_right]
  exact (mem_ball_zero_iff.mp (F (mem_ball_zero_iff.mpr J))).le

public theorem interior_action {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    let D := domain (L:Filter ι) c κ₀ (fun v ↦ κ₀ v+1)
    let Z := postLimit (L:Filter ι) c κ₀
    let U := deepLimit (L:Filter ι) c κ₀
    ∃ x : ℂ, ∃ G : ℂ → ℂ, ∃ r d C : ℝ,
      x ≠ 0 ∧ x ∉ D ∧ LocalReturn Z x G r ∧ LocalReturn U x G r ∧
      1 < C ∧ 0 < d ∧ C*d < r ∧
      ∀ a : ℝ, 0 < a → a ≤ d → ∃ z ∈ U, a ≤ dist z x ∧ dist z x ≤ C*a := by
  intro D Z U
  obtain ⟨θ,R₀,N,x,v,y,H⟩ := interior_focus L s b t e w
  have u := H.nonzero s b
  have a : 1 ≤ T+1 := by linarith only [t]
  have V : U = Z ∩ D := H.fine.deep s b a v
  obtain ⟨ρ,q,Q⟩ := isolated L u (half_pos y) (local_bound y H)
  obtain ⟨r,C,p,g,J⟩ := H.annuli L s b a v
  obtain ⟨I,K,G,R₁,_,_,M,_⟩ := H.limit L s b a v
  obtain ⟨d,h,f⟩ := M.restrict_deep q Q H.missing
  have A : LocalReturn U x G d := by rw [V];exact f
  have l : ball (0:ℂ) d ⊆ ball 0 R₁ := ball_subset_ball h
  have W : LocalReturn Z x G d := ⟨f.pos,M.analytic.mono l,M.injective.mono l,M.fixes,
    M.slope,M.unstable,fun _ m z ↦ M.forward _ m (z.trans_le h)⟩
  have Y := zero_lt_one.trans g
  let δ := min r (min (d/2) ρ/C)
  have B₀ : 0 < δ := lt_min p (div_pos (lt_min (half_pos f.pos) q) Y)
  have F : C*δ ≤ min (d/2) ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ Y).mp (min_le_right _ _)
  refine ⟨x,G,d,δ,C,u,H.missing,W,A,g,B₀,
    lt_of_le_of_lt (F.trans (min_le_left _ _)) (half_lt_self f.pos),?_⟩
  intro D₀ P Y₀
  obtain ⟨z,m,n,o⟩ := J D₀ P (Y₀.trans (min_le_left _ _))
  refine ⟨z,?_,n,o⟩
  rw [V]
  exact ⟨m,Q z (P.trans_le n) (o.trans ((mul_le_mul_of_nonneg_left Y₀ Y.le).trans
    (F.trans (min_le_right _ _))))⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
