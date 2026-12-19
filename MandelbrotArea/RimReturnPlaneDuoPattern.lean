module

public import MandelbrotArea.RimReturnPlaneDuoIsolated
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
# Testing only the order of visits to two isolated prefix values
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

/-- Two visits to the first disk are complete before the first visit to the second
disk, and the second disk is itself visited twice. No quantitative closeness or
parameter motion is needed inside either disk. -/
@[expose] public def Pattern (c : ℂ) (k : ℕ) (x y : ℂ) (R : ℝ) :=
  ∃ i j n m : ℕ, i < j ∧ j ≤ k ∧ n < m ∧ m ≤ k ∧
    i ∈ visits c k k x R ∧ j ∈ visits c k k x R ∧
    n ∈ visits c k k y R ∧ m ∈ visits c k k y R ∧
    ∀ v ∈ visits c k k y R, j ≤ v

@[expose] public def Alone (D : Set ℂ) (x : ℂ) (R : ℝ) :=
  x ∉ D ∧ ∀ z ∈ closedBall x R, z ≠ x → z ∈ D

public lemma Alone.focus (u : Alone (domain l c κ₀ (fun i ↦ κ₀ i+1)) x R) (p : 0 < ε) :
    ∀ᶠ i in l, ∀ j ∈ visits c (κ₀ i) (κ₀ i) x R,
      dist (Moment.point c (κ₀ i) j) x ≤ ε := by
  have a := avoid_compact (l:=l) (κ₀:=κ₀) (c:=c)
    ((isCompact_closedBall x R).diff (isOpen_ball (x:=x) (ε:=ε)))
    (fun z j ↦ u.2 z j.1 (fun e ↦ j.2 (e.symm ▸ mem_ball_self p)))
  filter_upwards [a] with i h j m
  have v := mem_visits.mp m
  exact le_of_not_gt fun y ↦ h j v.1 ⟨mem_closedBall.mpr v.2,fun w ↦ y.not_ge (mem_ball.mp w).le⟩

public theorem pattern_test (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < R)
    (u : Alone (domain l c κ₀ (fun i ↦ κ₀ i+1)) x R)
    (v : Alone (domain l c κ₀ (fun i ↦ κ₀ i+1)) y R)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) l (𝓝 0))
    (w : ∃ᶠ i in l, Shielded c (κ₀ i) B ∧ Pattern c (κ₀ i) x y R) :
    ∃ T d : ℝ, ∃ N : ℕ, 1 ≤ T ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ i in l, Two c B T d N ε (κ₀ i) := by
  obtain ⟨r,_,J,a,_,F⟩ := isolated_count (l:=l) (κ₀:=κ₀) (x:=x) s b ⟨u.1,R,p,u.2⟩
  obtain ⟨t,_,K,g,_,G⟩ := isolated_count (l:=l) (κ₀:=κ₀) (x:=y) s b ⟨v.1,R,p,v.2⟩
  let d := min R (min r t)
  let T := max 1 (max ‖x‖ ‖y‖)
  refine ⟨T,d,J+K,le_max_left _ _,lt_min p (lt_min a g),?_⟩
  intro ε e
  apply (w.and_eventually (F.and (G.and ((u.focus e).and ((v.focus e).and
    (q.eventually (gt_mem_nhds e))))))).mono
  rintro i ⟨⟨h,n,j,l,m,A,D,E,H,N,P,Q,W,X⟩,f,g₁,x₀,y₀,s₀⟩
  have incl {i j k : ℕ} {x : ℂ} {t : ℝ} (j₀ : j ≤ k) (l : d ≤ t) :
      visits c i j x d ⊆ visits c i k x t :=
    fun _ a ↦ mem_visits.mpr ⟨(mem_visits.mp a).1.trans j₀,(mem_visits.mp a).2.trans l⟩
  refine ⟨s₀,h,n,j,l,m,x,y,
    ⟨A,D,(le_max_left _ _).trans (le_max_right _ _),x₀ _ N,x₀ _ P⟩,
    ⟨E,H,(le_max_right _ _).trans (le_max_right _ _),y₀ _ Q,y₀ _ W⟩,
    fun _ z ↦ X _ (incl H (min_le_left _ _) z),?_⟩
  have l₀ : d ≤ min r t := min_le_right _ _
  exact Nat.add_le_add
    ((Finset.card_le_card (incl D (l₀.trans (min_le_left _ _)))).trans (f h).1)
    ((Finset.card_le_card (incl H (l₀.trans (min_le_right _ _)))).trans (g₁ h).1)

public theorem pattern_shells (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 < R) (g : Shells O (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (u : Alone (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) x R)
    (v : Alone (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) y R)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (w : ∃ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧ Pattern c (κ₀ i) x y R) : Ample c := by
  obtain ⟨T,d,N,t,o,H⟩ := pattern_test s b p u v q w
  exact Duo.shells_coverage L s b t o g j H

public theorem pattern_disconnected (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 < R) (h : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (u : Alone (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) x R)
    (v : Alone (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) y R)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (w : ∃ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧ Pattern c (κ₀ i) x y R) : Ample c := by
  obtain ⟨T,d,N,t,o,H⟩ := pattern_test s b p u v q w
  exact Duo.disconnected_coverage L s b t o h H

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
