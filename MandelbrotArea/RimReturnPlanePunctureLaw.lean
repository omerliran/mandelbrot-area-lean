module

public import MandelbrotArea.RimReturnPlanePunctureFibers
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The pullback equation away from the singular set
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
@[expose] public def cut (f : ℂ → ℂ) (W O : Set ℂ) :=
  Oᶜ ∪ (W ∩ f ⁻¹' Oᶜ)

public lemma off_cut (m : z ∈ W) : z ∉ cut f W O ↔ z ∈ O ∧ f z ∈ O := by
  simp [cut,m]

public lemma cut_count (g : SheetMap f W) (h : Form H O) :
    (cut f W O).Countable :=
  h.small.union (g.preimage h.small)

public lemma cut_open (g : SheetMap f W) (h : Form H O) : IsOpen (W \ cut f W O) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨m,w⟩
  obtain ⟨t,u⟩ := (off_cut m).mp w
  filter_upwards [g.op.mem_nhds m,h.op.mem_nhds t,
    (g.hol z m).continuousAt (h.op.mem_nhds u)] with x a b c
  exact ⟨a,(off_cut a).mpr ⟨b,c⟩⟩

public structure Law (f H : ℂ → ℂ) (W O : Set ℂ) (a : ℂ) : Prop where
  sheetMap : SheetMap f W
  form : Form H O
  scale : a ≠ 0
  balance : ∀ z ∈ W, z ∈ O → f z ∈ O → (deriv f z)^2*H (f z) = a*H z

public theorem coefficient (g : SheetMap f W) (h : Form H O)
    (o : IsOpen S) (m : S.Nonempty) (k : S ⊆ W)
    (q : ∀ z ∈ S, Flight.deficit (H z) ((deriv f z)^2*H (f z)) = 0) :
    ∃ a, Law f H W O a := by
  let D := W \ cut f W O
  have j : IsPreconnected D := remove g.op g.connected (cut_count g h)
  have t : AnalyticOnNhd ℂ H D := fun z r ↦ h.hol _ ((off_cut r.1).mp r.2).1
  have u : AnalyticOnNhd ℂ (fun z ↦ (deriv f z)^2 * H (f z)) D :=
    fun z r ↦ ((g.hol.deriv _ r.1).pow 2).mul
      ((h.hol _ ((off_cut r.1).mp r.2).2).comp (g.hol z r.1))
  obtain ⟨x,l⟩ := m
  obtain ⟨y,v,P⟩ := (thick o ((cut_count g h).union h.small_bad) l).exists
  have B : ∃ z ∈ S ∩ D, H z ≠ 0 := by
    have b : y ∈ Form.good H O := Classical.byContradiction (fun r ↦ P (Or.inr r))
    exact ⟨y,⟨v,k v,fun r ↦ P (Or.inl r)⟩,b.2⟩
  obtain ⟨a,e,F⟩ := proportional j (o.inter (cut_open g h)) inter_subset_right
    t u B (fun _ r ↦ q _ r.1)
  exact ⟨a,g,h,e,fun z d A B ↦ F z ⟨d,(off_cut d).mpr ⟨A,B⟩⟩⟩

public theorem chart_law (g : SheetMap f W) (h : Form H O)
    (S₀ : Span G v D univ) (d : v ≠ 0) (m : Matches f G v D)
    (k : region G D ⊆ W) (o : IsOpen V₀) (j : V₀.Nonempty)
    (s : V₀ ⊆ D) (r : Direct G H v V₀) :
    ∃ a, Law f H W O a := by
  obtain ⟨y,b⟩ := j
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (G y) (by decide : 0 < (2:ℕ))
  have t : region G V₀ ⊆ W := (preimage_mono (image_mono s)).trans k
  refine coefficient g h (S₀.opened s o) ⟨z,y,b,e.symm⟩ t ?_
  intro w p
  have l := g.hol _ (t p)
  obtain ⟨x,i,L⟩ := p
  change G x = w^2 at L
  have v₀ := match_slope S₀ d m (s i) L.symm l
  have u := r _ i w L.symm
  rw [m _ (s i) _ L.symm]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero 2 (S₀.deriv_ne (s i))))
  rw [← Flight.homogeneous,mul_zero,← mul_assoc ((deriv G x)^2) ((deriv f w)^2),
    ← mul_pow,v₀,show (2*w*v)^2 = 4*G x*v^2 by rw [L];ring]
  exact u

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
