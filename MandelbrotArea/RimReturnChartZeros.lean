module

public import MandelbrotArea.RimReturnChartPropagate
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
# Branching forces the zeros of a limiting differential to propagate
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

/-- An analytic function outside its identically-zero branch has only
finitely many zeros in a compact subdomain. -/
public theorem finite (u : IsPreconnected O) (h : AnalyticOnNhd ℂ H O)
    (n : ¬EqOn H 0 O) (k : IsCompact W) (w : W ⊆ O) :
    (W ∩ {z | H z = 0}).Finite := by
  by_contra f
  obtain ⟨x,m,p⟩ := Set.Infinite.exists_accPt_of_subset_isCompact f k
    inter_subset_left
  exact n (h.eqOn_zero_of_preconnected_of_frequently_eq_zero u (w m)
    ((accPt_iff_frequently_nhdsNE.mp p).mono fun _ e ↦ e.2))

public theorem Span.zeros (a : Span G v D O) (d : v ≠ 0) (u : IsPreconnected O)
    (h : AnalyticOnNhd ℂ H O) (o : IsOpen V₀) (j : V₀.Nonempty)
    (s : V₀ ⊆ D) (r : Direct G H v V₀) :
    H 0 = 0 ∧ ∀ y ∈ D, ∀ z : ℂ, z^2 = G y → (H z = 0 ↔ z = 0 ∨ H (v*y) = 0) := by
  by_cases n : EqOn H 0 O
  · obtain ⟨y,e,p⟩ := a.critical
    exact ⟨n (a.lift ⟨y,e,by simpa using p⟩),
      fun y l z w ↦ iff_of_true (n (a.lift ⟨y,l,w.symm⟩)) (Or.inr (n (a.target l)))⟩
  obtain ⟨A,b,k⟩ := a.balance u h n o j s r
  have f (y) (m : y ∈ D) (z : ℂ) (l : z^2 = G y) :
      H z = 0 ↔ z = 0 ∨ H (v*y) = 0 := by
    have t := congrArg (fun x : ℂ ↦ x = 0) (k y m z l)
    have y₀ := a.deriv_ne m
    simp only [← l,mul_eq_zero,OfNat.ofNat_ne_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      b,y₀,false_or] at t
    simpa [d] using t.symm
  obtain ⟨p,l,v⟩ := a.critical
  exact ⟨(f p l 0 (by simpa using v.symm)).mpr (Or.inl rfl),f⟩

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
