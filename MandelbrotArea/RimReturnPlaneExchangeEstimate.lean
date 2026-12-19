module

public import MandelbrotArea.RimReturnPlaneExchangeNormalize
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
# A transfer bound with no assumed growth of the differential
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
variable {S₀ : ℝ → ℕ → Prop}

public theorem estimate_via (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (p : 1 ≤ M)
    (q : Via c M S₀) :
    ∃ r R : ℝ, 0 < r ∧ 2*M ≤ R ∧
    ∀ {k : ℕ} {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → S₀ r k → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
      w ∈ patch c k M → ‖zoom (critical k c) F w‖ ≤ R*X := by
  let L := Ultrafilter.of (atTop:Filter ℝ)
  obtain ⟨δ,u,K⟩ := unobstructed_via L s h b
  by_contra! V
  let D := fun x : ℝ ↦ max x (2*M)
  have d : Tendsto D (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun x ↦ le_max_left x (2*M)) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  have i (x : ℝ) : 0 < D x := lt_of_lt_of_le (by linarith only [p]) (le_max_right _ _)
  choose k F X w a e j v y A g E using fun x ↦ V (min δ (1/D x)) (D x)
    (lt_min u (one_div_pos.mpr (i x))) (le_max_right _ _)
  choose Z z P J N S R using fun x ↦ normalize p (le_max_right _ _) (v x) (y x) (A x) (g x) (E x)
  have small : Tendsto (fun x ↦ ‖critical (k x) c‖) (L:Filter ℝ) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ (a x).le.trans (min_le_right _ _))
      (tendsto_const_nhds.div_atTop d)
  have T : Tested c k (L:Filter ℝ) Z B :=
    ⟨e,fun x ↦ 1/D x,tendsto_const_nhds.div_atTop d,P⟩
  have b₀ : Holomorphic (L:Filter ℝ) (forms c k Z) (domain (L:Filter ℝ) c k (fun x ↦ k x+1)) :=
    on_windows (ν₀:=fun x ↦ k x+1) (Eventually.of_forall J) d
  have A₀ : Across (L:Filter ℝ) c k M := by
    intro t m o
    obtain ⟨r,w₀,h₀,i₀,H⟩ := q.circles t m o
    have W : Tendsto (fun x ↦ 1/D x) (L:Filter ℝ) (𝓝 0) := tendsto_const_nhds.div_atTop d
    refine ⟨_,i₀,?_⟩
    filter_upwards [W.eventually (ge_mem_nhds h₀)] with x y₀
    exact H _ (q.relax ((min_le_right _ _).trans y₀) (j x))
  exact K (fun x ↦ (a x).trans_le (min_le_left _ _)) T small b₀ p g N S R A₀

public theorem estimate (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (p : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r R : ℝ, 0 < r ∧ 2*M ≤ R ∧
    ∀ {k : ℕ} {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → Rings c k M Γ → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
      w ∈ patch c k M → ‖zoom (critical k c) F w‖ ≤ R*X := by
  exact estimate_via s h b p (via_rings q)

public theorem Via.mono (h : Via c M S₀) (m : 1 ≤ M) (p : M ≤ R) :
    Via c R S₀ := by
  have v (k) : reference c k M ⊆ reference c k R :=
    image_mono (larger (one_pos.trans_le m) p)
  refine ⟨h.relax,?_⟩
  intro δ i a
  obtain ⟨r,d,l,j,F⟩ := h.circles δ i a
  refine ⟨r,d,l,j,?_⟩
  intro n x z u
  obtain ⟨t,g,Q⟩ := F n x z u
  exact ⟨t,g,fun y o z H b₁ N E W ↦ Q y o z H b₁ N E (fun k l u ↦ W k l (v n u))⟩

/-- Estimates on every larger window, uniformly at sufficiently small test scales.
This lets the collision argument accept barriers other than circles. -/
public structure Access (c : ℂ) (M : ℝ) (S₀ : ℝ → ℕ → Prop) : Prop where
  relax : ∀ {v w : ℝ} {k : ℕ}, v ≤ w → S₀ v k → S₀ w k
  bound : ∀ {B P : ℝ}, InfiniteReturns c → ¬Ample c → 1 ≤ B → 1 ≤ M → M ≤ P →
    ∃ r R : ℝ, 0 < r ∧ 2*P ≤ R ∧
    ∀ {k : ℕ} {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → S₀ r k → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
      w ∈ patch c k P → ‖zoom (critical k c) F w‖ ≤ R*X

public theorem Access.mono (h : Access c M S₀) (m : 1 ≤ M) (p : M ≤ R) :
    Access c R S₀ :=
  ⟨h.relax,fun s v b _ e ↦ h.bound s v b m (p.trans e)⟩

public theorem Via.access (h : Via c M S₀) : Access c M S₀ :=
  ⟨h.relax,fun s v b m p ↦ estimate_via s v b (m.trans p) (h.mono m p)⟩

public instance : Coe (Via c M S₀) (Access c M S₀) := ⟨Via.access⟩

public theorem estimate_eq_via (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (p : 1 ≤ M)
    (q : Access c M S₀) :
    ∃ r R : ℝ, 0 < r ∧ M ≤ R ∧
    ∀ {k : ℕ} {F H : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → S₀ r k → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ H (patch c k R) →
      (∀ z, TestedOn c k R z → zoom (critical k c) F z = H z) →
      TestedOn c k M w → ‖H w‖ ≤ R*X := by
  obtain ⟨r,R,i,l,V⟩ := q.bound s h b p le_rfl
  have L : 1 ≤ R := by linarith only [p,l]
  have m : M ≤ 2*R := by linarith only [p,l]
  refine ⟨r,2*R,i,m,?_⟩
  intro k F H X w u v j t y A g e
  have E := Moment.window_iff.mpr e
  rw [← g w (Moment.window_iff.mp (larger (one_pos.trans_le p) m E))]
  exact (V u v j t y (analytic_zoom L A g) E).trans (mul_le_mul_of_nonneg_right
    (by linarith only [L]) y)

public theorem estimate_eq (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (p : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r R : ℝ, 0 < r ∧ M ≤ R ∧
    ∀ {k : ℕ} {F H : ℂ → ℂ} {X : ℝ} {w : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → Rings c k M Γ → Budget c 0 F X → 0 ≤ X →
      AnalyticOnNhd ℂ H (patch c k R) →
      (∀ z, TestedOn c k R z → zoom (critical k c) F z = H z) →
      TestedOn c k M w → ‖H w‖ ≤ R*X := by
  exact estimate_eq_via s h b p (via_rings (M:=M) q).access

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
