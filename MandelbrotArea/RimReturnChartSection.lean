module

public import MandelbrotArea.RimReturnChartCompact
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
# The tested portion can be restricted to any neighborhood of the critical value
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

public lemma section_open (D : Set ℂ) (oD : IsOpen D) (pD : p ∈ D) (sD : D ⊆ ball 0 1) (a : Family G K) (i : ‖p‖ < 1) (z : G p = 0)
    (m : v ≠ 0) (o : IsOpen U) (u : Dense U) (r : 0 < ρ) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧
      ∀ y ∈ V, v*y ∈ U ∧ ∀ x : ℂ, x^2 = G y → 0 < ‖x‖ ∧ ‖x‖ < ρ := by
  have p₀ := mem_ball_zero_iff.mpr i
  have h := (a.analytic _ p₀).continuousAt
  have t : D ∩ G ⁻¹' ball 0 (ρ^2) ∈ 𝓝 p :=
    inter_mem (oD.mem_nhds pD) (h (by rw [z]; exact ball_mem_nhds _ (by positivity)))
  obtain ⟨η,d,T⟩ := Metric.mem_nhds_iff.mp t
  let W := ball p η \ {p}
  have A : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  have B : W.Nonempty := by
    by_contra y
    have C : ball p η ⊆ {p} := by
      intro x l
      exact by_contra fun e ↦ y ⟨x,l,e⟩
    exact (infinite_of_mem_nhds _ (ball_mem_nhds p d)) ((finite_singleton p).subset C)
  have Q : ((fun w : ℂ ↦ w/v) ⁻¹' W).Nonempty := by
    obtain ⟨x,q⟩ := B
    exact ⟨x*v,show x*v/v ∈ W by rwa [mul_div_cancel_right₀ _ m]⟩
  obtain ⟨w,l,k⟩ := u.inter_open_nonempty _ (A.preimage (continuous_id'.div_const v)) Q
  refine ⟨W ∩ (fun x ↦ v*x) ⁻¹' U,
    A.inter (o.preimage (continuous_const.mul continuous_id')),
    ⟨w/v,l,show v*(w/v) ∈ U by rwa [mul_div_cancel₀ _ m]⟩,
    fun _ t ↦ (T t.1.1).1,?_⟩
  intro y f
  refine ⟨f.2,?_⟩
  intro x e
  obtain ⟨l,k⟩ := T f.1.1
  have j : ‖x‖^2 < ρ^2 := by
    rw [← norm_pow,e]
    exact mem_ball_zero_iff.mp k
  refine ⟨norm_pos_iff.mpr ?_,lt_of_pow_lt_pow_left₀ 2 r.le j⟩
  intro b
  rw [b,zero_pow (by decide),← z] at e
  exact f.1.2 (a.injective (sD l) p₀ e.symm)

public lemma shield_size [l.NeBot] (s : InfiniteReturns c)
    (T : ∀ i, Shielded c (κ₀ i) B) (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) :
    1 ≤ B*‖G 0‖ := by
  have u : Tendsto (fun i ↦ Y i 0) l (𝓝 (G 0)) :=
    (a.chart 0 (by simp)).comp tendsto_id tendsto_const_nhds
  refine ge_of_tendsto (u.norm.const_mul B) (Eventually.of_forall ?_)
  intro i
  have q := T i _ (a.marker i).time _ (a.marker i).root
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,mul_left_comm] at q
  have x := norm_pos_iff.mpr (s.no_center (κ₀ i))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos x)
  rwa [mul_one]

public lemma root_size [l.NeBot] (s : InfiniteReturns c)
    (T : Tested c κ₀ l Z₀ B) (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K) :
    1 ≤ B*‖G 0‖ := shield_size s T.shield a

public theorem detected [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ l Z₀ B)
    (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (d : IsOpen D) (p₀ : p ∈ D) (f : D ⊆ ball 0 1)
    (o : IsOpen U) (u : Dense U) (m : 0 < t)
    (w : ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular l (forms c κ₀ Z₀) H x) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ Direct G H v V := by
  obtain ⟨ρ,r,J⟩ := saturate s b k T
  have v₀ := norm_pos_iff.mp (one_pos.trans_le a.scale)
  obtain ⟨V,g,h,q,z⟩ := section_open D d p₀ f a.family a.inside
    a.zero v₀ o u (lt_min m r)
  refine ⟨V,g,h,q,?_⟩
  intro y i x e
  obtain ⟨l,x₀⟩ := z _ i
  obtain ⟨j,x₁⟩ := x₀ x e
  exact J a j (lt_min_iff.mp x₁).2 (mem_ball_zero_iff.mp (f (q i))) e
    (w _ (.inl ⟨j,(lt_min_iff.mp x₁).1⟩)) (w _ (.inr l))

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
