module

public import MandelbrotArea.RimReturnPlaneFlightDetour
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
# Removing countable additions and joining to a boundary around the origin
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
variable {Z : Set ℂ}

/-- Any connected subset meeting the complement of the closed set would project a
nondegenerate interval onto distances taken on the countable remainder. -/
public theorem add_countable (h : IsClosed Z) (t : IsTotallyDisconnected Z)
    (d : (U \ Z).Countable) : IsTotallyDisconnected U := by
  intro S l g
  by_cases e : S ⊆ Z
  · exact t S e g
  obtain ⟨x,a,b⟩ := not_subset.mp e
  obtain ⟨r,p,i⟩ := Metric.isOpen_iff.mp h.isOpen_compl x b
  have eq (y : ℂ) (w : y ∈ S) : y = x := by
    by_contra ne
    obtain ⟨ε,q,u⟩ := exists_between (lt_min p (dist_pos.mpr ne))
    let f := fun z ↦ dist z x
    have I := (g.image f (continuous_id.dist continuous_const).continuousOn).Icc_subset
      (show (0 : ℝ) ∈ f '' S from ⟨x,a,dist_self x⟩) (mem_image_of_mem f w)
    have F : Icc 0 ε ⊆ f '' (U \ Z) := by
      intro r₀ m
      obtain ⟨z,v,j⟩ := I ⟨m.1,m.2.trans (u.le.trans (min_le_right _ _))⟩
      exact ⟨z,⟨l v,i (mem_ball.mpr (j.le.trans_lt
        (m.2.trans_lt (u.trans_le (min_le_left _ _)))))⟩,j⟩
    have A := measure_mono (μ:=volume) F
    rw [Real.volume_Icc,sub_zero,(d.image f).measure_zero volume] at A
    exact (ENNReal.ofReal_pos.mpr q).not_ge A
  intro _ i _ j
  exact (eq _ i).trans (eq _ j).symm

public lemma dense_outside (t : IsTotallyDisconnected Z) : Dense Zᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨x,m⟩
  obtain ⟨r,p,b⟩ := Metric.isOpen_iff.mp o x m
  by_contra n
  have sub : ball x r ⊆ Z := fun z i ↦ by_contra fun j ↦ n ⟨z,b i,j⟩
  have e := t _ sub (convex_ball _ _).isPreconnected
  obtain ⟨y,j,a⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s:={x}ᶜ) (eventually_mem_set.mpr (ball_mem_nhds x p))).and
      self_mem_nhdsWithin).exists
  exact a (e j (mem_ball_self p))

public lemma surround_hull (k : IsCompact S) (m : x ∈ S) :
    x ∈ solid (frontier S) := by
  intro f d C _ i
  exact Complex.norm_le_of_forall_mem_frontier_norm_le k.isBounded
    d.diffContOnCl i (subset_closure m)

/-- Approach any requested point while enclosing the origin in the entire hull
of a compact connected set missing the obstacle. -/
public theorem encircle (h : IsClosed Z) (t : IsTotallyDisconnected Z)
    (o : ℂ) (p : 0 < r) :
    ∃ U ⊆ Zᶜ, IsCompact U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ solid U ∧
      ∃ y ∈ U, dist o y < r := by
  obtain ⟨y,m,b⟩ := (dense_outside t).exists_dist_lt o p
  obtain ⟨K,k,a,_,g,i⟩ := surround h t 0 one_pos
  have f := surround_hull k (interior_subset a)
  have l : (frontier K).Nonempty := by
    by_contra n
    have q := f (fun _ ↦ 1) (differentiable_const _) 0 le_rfl
      (fun z j ↦ (n ⟨z,j⟩).elim)
    norm_num at q
  obtain ⟨z,v⟩ := l
  obtain ⟨D,j,d,e,C,w⟩ := bypass h t m (disjoint_left.mp i v)
  exact ⟨D ∪ frontier K,union_subset j (fun _ u ↦ disjoint_left.mp i u),
    C.union (k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset),
    w.union z e v g,Envelope.mono subset_union_right f,y,Or.inl d,b⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
