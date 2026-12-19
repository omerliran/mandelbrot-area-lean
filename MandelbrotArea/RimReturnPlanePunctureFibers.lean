module

public import MandelbrotArea.RimReturnPlanePunctureDomain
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
# Countable exceptional sets for functions and their compositions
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
public lemma zero_count (g : AnalyticOnNhd ℂ f W) (k : IsPreconnected W)
    (n : ¬ EqOn f 0 W) : {x ∈ W | f x = 0}.Countable := by
  apply Sweep.LimitPosts.discrete_countable
  rintro x ⟨m,_⟩
  rw [mem_derivedSet,accPt_iff_frequently_nhdsNE,not_frequently]
  rcases (g _ m).eventually_eq_zero_or_eventually_ne_zero with v | v
  · exact (n (g.eqOn_zero_of_preconnected_of_eventuallyEq_zero k m v)).elim
  filter_upwards [v] with z t q
  exact t q.2

/-- An analytic limit, allowed to have arbitrary singularities on a
closed countable set. -/
public structure Form (H : ℂ → ℂ) (O : Set ℂ) : Prop where
  op : IsOpen O
  small : (Oᶜ).Countable
  hol : AnalyticOnNhd ℂ H O
  live : ¬ EqOn H 0 O

@[expose] public def Form.good (H : ℂ → ℂ) (O : Set ℂ) :=
  {x ∈ O | H x ≠ 0}

public lemma Form.open_good (h : Form H O) : IsOpen (Form.good H O) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨m,d⟩
  exact inter_mem (h.op.mem_nhds m) ((h.hol _ m).continuousAt.eventually_ne d)

public lemma Form.small_bad (h : Form H O) : ((Form.good H O)ᶜ).Countable := by
  apply (h.small.union (zero_count h.hol (whole h.small) h.live)).mono
  intro z v
  by_cases m : z ∈ O
  · exact Or.inr ⟨m,Classical.byContradiction fun n ↦ v ⟨m,n⟩⟩
  exact Or.inl m

public structure SheetMap (f : ℂ → ℂ) (W : Set ℂ) : Prop where
  op : IsOpen W
  connected : IsPreconnected W
  hol : AnalyticOnNhd ℂ f W
  moves : ∃ x ∈ W, ∃ y ∈ W, f x ≠ f y

namespace SheetMap
variable (Λ₀ : SheetMap f W)
include Λ₀

public lemma constant (h : EqOn f (fun _ ↦ a) W) : False := by
  obtain ⟨x,p,y,q,d⟩ := Λ₀.moves
  exact d ((h p).trans (h q).symm)

public lemma fiber (a : ℂ) : {x ∈ W | f x = a}.Countable := by
  have d : AnalyticOnNhd ℂ (fun z ↦ f z - a) W :=
    fun z m ↦ (Λ₀.hol z m).sub analyticAt_const
  have h : ¬EqOn (fun z ↦ f z - a) 0 W :=
    fun t ↦ Λ₀.constant (a:=a) (fun _ p ↦ sub_eq_zero.mp (t p))
  simpa [sub_eq_zero] using zero_count d Λ₀.connected h

public lemma preimage (e : E.Countable) : (W ∩ f ⁻¹' E).Countable := by
  apply (e.biUnion (fun a _ ↦ Λ₀.fiber a)).mono
  rintro z ⟨m,v⟩
  exact mem_iUnion.mpr ⟨f z,mem_iUnion.mpr ⟨v,m,rfl⟩⟩

end SheetMap

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
