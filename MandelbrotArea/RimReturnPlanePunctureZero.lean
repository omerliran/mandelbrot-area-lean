module

public import MandelbrotArea.RimReturnPlanePunctureLaw
public import MandelbrotArea.RimReturnPlanePunctureExplosion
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
# Transport of a zero through arbitrary intermediate singularities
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
/-- A continuous representative off a countable set. -/
@[expose] public def vanishes (H : ℂ → ℂ) (x : ℂ) :=
  ∃ g : ℂ → ℂ, ContinuousAt g x ∧ g x = 0 ∧
    ∃ S : Set ℂ, S.Countable ∧ ∀ᶠ z in 𝓝 x, z ∉ S → H z = g z

public lemma vanishes.bad (v : vanishes H x) (h : Form H O) : x ∉ Form.good H O := by
  obtain ⟨g,t,q,S,s,p⟩ := v
  rintro ⟨m,n⟩
  refine n (Eq.trans ?_ q)
  exact tendsto_nhds_unique_of_frequently_eq (h.hol _ m).continuousAt t
    (((thick h.op s m).and_eventually p).mono (fun _ w ↦ w.2 w.1.2))

namespace Law
variable (P₀₀ : Law f H univ O a)
include P₀₀

public lemma pull (j : ContinuousAt g (f x)) (m : deriv f x = 0 ∨ g (f x) = 0)
    (s : S.Countable) (w : ∀ᶠ z in 𝓝 (f x), z ∉ S → H z = g z) :
    vanishes H x := by
  have b := P₀₀.sheetMap
  have v := b.hol _ (mem_univ x)
  let B (z : ℂ) := (deriv f z)^2*g (f z)/a
  have t : ContinuousAt B x :=
    ((v.deriv.continuousAt.pow 2).mul (j.comp v.continuousAt)).div_const _
  refine ⟨B,t,?_,_,(cut_count b P₀₀.form).union (b.preimage s),?_⟩
  · rcases m with h|h <;> simp [B,h]
  filter_upwards [v.continuousAt.eventually w] with z l e
  obtain ⟨u,r⟩ := (off_cut (mem_univ z)).mp
    (show z ∉ cut f univ O from fun h ↦ e (Or.inl h))
  unfold B
  rw [← l (fun h ↦ e (Or.inr ⟨mem_univ _,h⟩)),P₀₀.balance _ (mem_univ _) u r,
    mul_div_cancel_left₀ _ P₀₀.scale]

public lemma through (v : vanishes H (f x)) : vanishes H x := by
  obtain ⟨g,t,q,S,s,p⟩ := v
  exact P₀₀.pull t (Or.inr q) s p

public lemma critical_zero (d : deriv f x = 0) (m : f x ∈ O) : vanishes H x :=
  P₀₀.pull (P₀₀.form.hol _ m).continuousAt (Or.inl d) countable_empty
    (Eventually.of_forall (fun _ _ ↦ rfl))

public lemma avoid (v : vanishes H y) (w : x ∈ Form.good H O) (n : ℕ) : f^[n] x ≠ y := by
  intro k
  have j : vanishes H (f^[n] x) := k.symm ▸ v
  suffices vanishes H x from this.bad P₀₀.form w
  clear k
  induction n with
  | zero => exact j
  | succ n ih =>
    rw [iterate_succ_apply'] at j
    exact ih (P₀₀.through j)

public theorem impossible (v : ∀ z, f (-z) = f z) (d : deriv f 0 = 0)
    (u : f 0 ≠ 0) (e : f b = 0) (m : f 0 ∈ O) : False := by
  have z := P₀₀.critical_zero d m
  have y := P₀₀.through (x:=b) (by rwa [e])
  apply explosion P₀₀.sheetMap.hol v d u e
  apply P₀₀.form.small_bad.mono
  intro w t p
  apply t
  refine ⟨0,b,fun k ↦ u (k.symm ▸ e),0,?_⟩
  filter_upwards [P₀₀.form.open_good.mem_nhds p] with x l n _
  exact ⟨P₀₀.avoid z l n,P₀₀.avoid y l n⟩

end Law

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
