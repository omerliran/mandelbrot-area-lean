module

public import MandelbrotArea.RimReturnChartZeros
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# One compact family of inverse iterates excludes any nonzero analytic limit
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
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}

/-- Inverse continuation of the origin stays in a compact subset.
Only the targets in this subset are involved in the hypothesis. -/
public structure Return (G : ℂ → ℂ) (v : ℂ) (D O W : Set ℂ) : Prop where
  span : Span G v D O
  scale : v ≠ 0
  regular : G 0 ≠ 0
  compact : IsCompact W
  inside : W ⊆ O
  origin : 0 ∈ W
  backward (x : ℂ) : x ∈ W → x/v ∈ D ∧ ∀ z : ℂ, z^2 = G (x/v) → z ∈ W

public theorem Return.vanish (a : Return G v D O W) (u : IsPreconnected O)
    (h : AnalyticOnNhd ℂ H O) (o : IsOpen V₀) (j : V₀.Nonempty)
    (s : V₀ ⊆ D) (r : Direct G H v V₀) : EqOn H 0 O := by
  by_contra n
  obtain ⟨e,p⟩ := a.span.zeros a.scale u h o j s r
  let S := W ∩ {z | H z = 0}
  let x : S := ⟨0,a.origin,e⟩
  have k (y : S) (z : ℂ) (l : z^2 = G (y.val/v)) : z ∈ S := by
    obtain ⟨i,b⟩ := a.backward y.val y.property.1
    refine ⟨b z l,(p _ i z l).mpr (Or.inr ?_)⟩
    rw [mul_div_cancel₀ _ a.scale]
    exact y.property.2
  choose f d using fun y : S ↦
    IsAlgClosed.exists_pow_nat_eq (G (y.val/v)) (by decide : 0 < (2:ℕ))
  let F : S → S := fun y ↦ ⟨f y,k y (f y) (d y)⟩
  have t : Injective F := by
    intro i j q
    have w : f i = f j := congrArg Subtype.val q
    have c : G (i.val/v) = G (j.val/v) := (d i).symm.trans
      ((congrArg (fun z : ℂ ↦ z^2) w).trans (d j))
    exact Subtype.ext ((div_left_inj' a.scale).mp
      (a.span.one (a.backward _ i.property.1).1 (a.backward _ j.property.1).1 c))
  let _ : Finite S := (finite u h n a.compact a.inside).to_subtype
  have w : (-f x)^2 = G (x.val/v) := (neg_sq _).trans (d x)
  obtain ⟨y,l⟩ := Finite.surjective_of_injective t ⟨-f x,k x _ w⟩
  have m : f y = -f x := congrArg Subtype.val l
  have b : G (y.val/v) = G (x.val/v) := (d y).symm.trans
    ((congrArg (fun z : ℂ ↦ z^2) m).trans w)
  have q : y = x := Subtype.ext ((div_left_inj' a.scale).mp
    (a.span.one (a.backward _ y.property.1).1 (a.backward _ x.property.1).1 b))
  rw [q] at m
  have v₀ : f x = 0 := by linear_combination m/2
  have c := d x
  rw [v₀] at c
  change 0^2 = G ((0:ℂ)/v) at c
  exact a.regular (by simpa using c.symm)

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
