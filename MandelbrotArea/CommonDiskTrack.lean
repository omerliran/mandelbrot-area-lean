module

public import MandelbrotArea.CommonDiskMotion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# Persistent marked restrictions along the interpolation axis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Corridor
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}

/-- Existence of thickened neighborhoods along an entire parameter
domain. Local widths need not be bounded below. -/
@[expose] public def Track (P : ℂ × ℂ → ℂ → ℂ) (L : ℂ → Set ℂ)
    (w : ℂ) (S : Set ℂ) : Prop :=
  ∀ a ∈ S, ∃ (D : Set (ℂ × ℂ)) (W T : Set ℂ), (a,0) ∈ D ∧ Region P D W T ∧
    ∀ b, (b,0) ∈ D → Mark P W (L b) w b

/-- The actual two-variable interpolation has quadratic-like
neighborhoods throughout the axis, all with the same marked label. -/
public theorem track (d : Deformation ((quad c)^[n+1]) U w S r H)
    (q : QuadraticLike ((quad c)^[n+1]) U V) (h : (0:ℂ) ∈ filled ((quad c)^[n+1]) U) :
    Track (perturb H c n) (fun b ↦ H b '' filled ((quad c)^[n+1]) U) w (ball 0 r) := by
  intro a v
  obtain ⟨X,Y,e,i,_,m⟩ := d.restrict q h
  have A (b) (t : b ∈ ball (0:ℂ) r) :
      Mark (perturb H c n) (H b '' X) (H b '' filled ((quad c)^[n+1]) U) w b := by
    obtain ⟨_,a₀,b₀,c₀⟩ := m b t
    exact ⟨a₀.symm ▸ b₀,by rw [OrbitPatch.central];exact a₀.symm,by rw [OrbitPatch.central];exact c₀⟩
  have B : QuadraticLike (perturb H c n (a,0)) (H a '' X) (H a '' Y) := by
    rw [OrbitPatch.central]
    exact (m _ v).1
  have C : (0:ℂ) ∈ filled (perturb H c n (a,0)) (H a '' X) := by
    rw [(A _ v).exact_set]
    exact (A _ v).fixed
  have J (x) (j : x ∈ H a '' X) : AnalyticAt ℂ (uncurry (perturb H c n)) ((a,0),x) := by
    obtain ⟨z,t,rfl⟩ := j
    apply perturb_analytic d q
    refine ⟨v,?_⟩
    change (H a).symm (H a z) ∈ S
    rw [Homeomorph.symm_apply_apply]
    exact i (subset_closure (e.inside (subset_closure t)))
  have E : ∀ᶠ p : ℂ × ℂ in 𝓝 (a,0), deriv (perturb H c n p) 0 = 0 := by
    filter_upwards [continuousAt_fst.eventually (isOpen_ball.eventually_mem v)] with p k
    exact (marked d q h k p.2).deriv
  obtain ⟨D,W,p,l,u⟩ := local_region B C J E
  rw [(A _ v).exact_set] at u
  have k := fit d q e.open_source l.buffer l.compact v u l.inside
  obtain ⟨Z,n₀,o₀,h₀⟩ := _root_.mem_nhds_iff.mp (k.and (isOpen_ball.eventually_mem v))
  have O := l.domain.inter (o₀.preimage continuous_fst)
  refine ⟨D ∩ Prod.fst ⁻¹' Z,W,H a '' X,⟨p,h₀⟩,⟨O,l.buffer,l.compact,l.inside,fun _ m ↦ l.joint _ m.1,
    fun _ m ↦ l.margin _ m.1,fun _ m ↦ l.fiber _ m.1⟩,?_⟩
  intro b j
  obtain ⟨⟨i,u⟩,k⟩ := n₀ (show b ∈ Z from j.2)
  exact (A b k).restrict i u

end Corridor
end
end MandelbrotArea.Periods.Parapuzzle
