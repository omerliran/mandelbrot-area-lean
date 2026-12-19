module

public import MandelbrotArea.RimReturnPlaneExpand
import Mathlib.Analysis.Normed.Module.Connected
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
# A locally finite backward invariant set restricts the iterates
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

/-- A nonzero auxiliary mark and the origin are both omitted along
every forward orbit starting off the set. -/
public structure Sparse (f : ℂ → ℂ) (E : Set ℂ) (b : ℂ) : Prop where
  regular : AnalyticOnNhd ℂ f univ
  mark : b ≠ 0
  first : 0 ∈ E
  second : b ∈ E
  backward : ∀ z, f z ∈ E → z ∈ E
  isolated : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < 2*r → y ≠ x → y ∉ E

@[expose] public def calm (f : ℂ → ℂ) :=
  {x : ℂ | ∃ r B : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ y ∈ ball x r, ‖f^[n] y‖ ≤ B}

namespace Sparse
variable (Ξ : Sparse f E b)
include Ξ

public lemma avoid (t : x ∉ E) (n : ℕ) : f^[n] x ∉ E := by
  induction n with
  | zero => exact t
  | succ n ih =>
    rw [iterate_succ_apply']
    exact fun h ↦ ih (Ξ.backward _ h)

public lemma omitted (h : ∀ z ∈ ball x r, z ∉ E) (n : ℕ) :
    Omits (fun z ↦ f^[n] z/b) x r := by
  refine ⟨fun z _ ↦ (iterates Ξ.regular n _ (mem_univ z)).div_const,?_,?_⟩
  · intro z m
    apply div_ne_zero _ Ξ.mark
    exact fun e ↦ Ξ.avoid (h _ m) n (e.symm ▸ Ξ.first)
  intro z m e
  exact Ξ.avoid (h _ m) n (((div_eq_one_iff_eq Ξ.mark).mp e).symm ▸ Ξ.second)

/-- The bounded point on the circle may depend on the iterate. -/
public lemma circle (p : 0 < r) (j : ∀ y, dist y x < 2*r → y ≠ x → y ∉ E)
    (w : ∀ n : ℕ, ∃ z ∈ sphere x r, ‖f^[n] z‖ ≤ B) : x ∈ calm f := by
  obtain ⟨m,K⟩ := Contacts.capacity 1 (ε:=Rigidity.safe (1/2)) (by
    unfold Rigidity.safe
    norm_num)
  let M := max 1 (B/‖(b:ℂ)‖)
  have b₀ := norm_pos_iff.mpr Ξ.mark
  refine ⟨r,Contacts.lift M m*‖(b:ℂ)‖,p,fun n y l ↦ ?_⟩
  refine maximum p ((iterates Ξ.regular n).mono (subset_univ _)) ?_ l
  intro u v
  obtain ⟨z,a,t⟩ := w n
  have A (g) (h : g ∈ sphere x r) :
      Omits (fun z ↦ f^[n] z/b) g (1/2*r) := by
    apply Ξ.omitted
    intro y e
    rw [mem_ball] at e
    have k := mem_sphere.mp h
    apply j
    · linarith only [p,k,e,dist_triangle y g x]
    intro d
    rw [d,dist_comm] at e
    linarith only [p,e,k]
  rw [← div_le_iff₀ b₀,← norm_div]
  apply Contacts.connected K (by norm_num) p (isPreconnected_sphere (by simp) x r)
    (a:=x) (fun _ q ↦ by rw [mem_sphere.mp q,one_mul]) A a v (le_max_left _ _)
  rw [norm_div]
  exact (div_le_div_of_nonneg_right t b₀.le).trans (le_max_right _ _)
end Sparse

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
