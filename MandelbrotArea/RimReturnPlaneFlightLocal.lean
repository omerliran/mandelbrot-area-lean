module

public import MandelbrotArea.RimReturnPlaneFlightDisconnected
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
# Local finiteness of blocked positions along just one open region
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
/-- A region off the limiting orbit from which the origin can be enclosed. -/
public structure Region (O : Set ℂ) : Prop where
  opened : IsOpen O
  connected : IsConnected O
  around : ∃ U ⊆ O, IsCompact U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ solid U

public lemma Region.continuum (g : Region O) (m : x ∈ O) :
    ∃ U ⊆ O, IsCompact U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ solid U ∧ x ∈ U := by
  obtain ⟨K,i,k,a,f⟩ := g.around
  have l : K.Nonempty := by
    by_contra n
    have q := f (fun _ ↦ 1) (differentiable_const _) 0 le_rfl
      (fun z j ↦ (n ⟨z,j⟩).elim)
    norm_num at q
  obtain ⟨z,v⟩ := l
  have H := (g.opened.isConnected_iff_isPathConnected.mp g.connected).joinedIn x m z (i v)
  have J : range H.somePath ⊆ O := range_subset_iff.mpr H.somePath_mem
  exact ⟨K ∪ range H.somePath,union_subset i J,k.union (isCompact_range H.somePath.continuous),
    a.union z v H.somePath.target_mem_range (isPreconnected_range H.somePath.continuous),
    Envelope.mono subset_union_left f,Or.inr H.somePath.source_mem_range⟩

public lemma Region.contacts (L : Ultrafilter ι) (s : InfiniteReturns c)
    (g : Region O) (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ) (m : o ∈ O)
    (p : 0 < d) (w : d ≤ ‖o‖) :
    {z ∈ ball o (d/128) | contact (L:Filter ι) c κ₀ (fun _ _ ↦ True) d z}.Finite := by
  obtain ⟨U,i,k,b,f,u⟩ := g.continuum m
  obtain ⟨η,a,H⟩ := flat_exclusion L s p w (i.trans j) k b f u
    (by rw [dist_self]; positivity)
  let E := fun (x : ℂ) (r : ℝ) (n : ℕ) ↦ x = o ∧ r = d ∧ ∀ l : ℕ, 0 < l →
    ¬WideFlat.DiskAt c (critical n c*o) l (d/‖o‖*‖critical n c*o‖) η
  have V : NoFlat c E := by
    intro r x _ _
    refine ⟨η,a,?_⟩
    rintro k n ⟨rfl,rfl,v⟩
    exact v n
  have e : ∀ᶠ i in (L:Filter ι), E o d (κ₀ i) := H.mono fun _ h ↦ ⟨rfl,rfl,h⟩
  obtain ⟨r,t⟩ := size_target o p
  refine ((Duration.finite (unlimited s V) e p w r t).image (Target o d)).subset ?_
  rintro z ⟨v,q⟩
  exact ⟨_,at_contact L s p w (mem_ball.mp v) q,target_unit _ _ p⟩

/-- No global assumption on the shape or dimension of the limiting orbit. -/
public theorem Region.blocked_finite (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (g : Region O) (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ) (m : x ∈ O)
    (v : x ≠ 0) (U₁ : ι → Set ℂ) :
    ∃ r : ℝ, 0 < r ∧ {z ∈ ball x r | Blocked (L:Filter ι) c κ₀ U₁ z}.Finite := by
  have y := norm_pos_iff.mpr v
  obtain ⟨R,p,i⟩ := Metric.isOpen_iff.mp g.opened x m
  obtain ⟨ε,l,H⟩ := clear_compact L (isCompact_closedBall x (R/2))
    (((closedBall_subset_ball (half_lt_self p)).trans i).trans j)
  obtain ⟨δ,a,b⟩ := exists_between (lt_min l (lt_min (half_pos y)
    (one_div_pos.mpr (show 0 < ‖x‖+R by positivity))))
  have u := b.le.trans (min_le_right _ _)
  have e := u.trans (min_le_left _ _)
  have w := (le_one_div (show 0 < ‖x‖+R by positivity) a).mpr (u.trans (min_le_right _ _))
  have d : 0 < δ/8 := by positivity
  have o : δ/8 ≤ ‖x‖ := by linarith only [a,e]
  refine ⟨min (R/2) (δ/8/128),by positivity,(g.contacts L s j m d o).subset ?_⟩
  rintro z ⟨k,f⟩
  obtain ⟨n,t⟩ := lt_min_iff.mp (mem_ball.mp k)
  refine ⟨mem_ball.mpr t,blocked_contact L s q f a ?_⟩
  filter_upwards [H] with h S
  have C := abs_norm_sub_norm_le z x
  rw [← dist_eq_norm] at C
  obtain ⟨c₀,c₁⟩ := abs_le.mp C
  exact ⟨by linarith only [c₀,t,e,a],by linarith only [w,c₁,n,p],
    fun _ _ r _ ↦ (b.le.trans (min_le_left _ _)).trans (S z (mem_closedBall.mpr n.le) r)⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
