module

public import MandelbrotArea.CoreCutoffCut
public import MandelbrotArea.CoreCutoffHeight
public import MandelbrotArea.CoreCutoffLow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Ray.Schwarz.SchwarzPick

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Simultaneous flux, support and local identities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}


  {H₀ H₁ : ℂ → ℝ} {A₀ : ℂ}
  {J₀ Lₛ : ℂ → ℂ}

  {G B₀ : ℂ → ℂ}
  {N T : Set ℂ} {χ : ℂ → ℝ}

/-- The field contributing the prescribed area on a compact set, with a
nonnegative remainder to be checked from its local formula on the core. -/
public structure CutField (S : Layout Idx) (T : Set ℂ) (s : ℝ) (B : ℂ → ℂ) : Prop where
  smooth : ∀ z, ContDiffAt ℝ 1 B z
  outside : ∃ R > 0, ∀ z, R ≤ ‖z‖ → B z = 0
  holes : ∀ z ∈ S.regionᶜ, B =ᶠ[𝓝 z] fun _ => 0
  core : ∀ z ∈ S.core, B =ᶠ[𝓝 z] weighted S.proj s
  target : ∀ z ∈ T, B =ᶠ[𝓝 z] field S.proj
  lower : ∀ i, (∫ z in S.lower i, Faber.bar B z) = -2 * (π:ℂ)

public theorem InnerCut.near_target {S : Layout Idx} (h : InnerCut S χ)
    (m : z ∈ S.core) (d : 1 < logDensity S.proj z - s) :
    masked S.proj s χ =ᶠ[𝓝 z] field S.proj := by
  have c := (S.cover.smooth_log S.domain m.1).continuousAt.sub_const s
  refine (h.on_core s m).trans ?_
  filter_upwards [c.eventually (lt_mem_nhds d)] with w b
  exact weighted_one b

public theorem InnerCut.lower {S : Layout Idx} (h : InnerCut S χ)
    (a : ∀ z ∈ S.middle, 1 < logDensity S.proj z - s) (i : Idx) :
    (∫ z in S.lower i, Faber.bar (masked S.proj s χ) z) = -2 * (π:ℂ) := by
  refine S.lower_flux i _ (h.smooth_mask s) ?_ ?_
  · obtain ⟨η,p,l⟩ := h.low i
    refine ⟨η,p,fun w j => ?_⟩
    rw [masked,l w j,zero_smul]
  · intro t
    have j := S.middle_point i t
    rw [masked,h.middle _ j,one_smul,weighted_one (a _ j)]

/-- A single choice of the outer threshold works on the prescribed
compact set and on every middle curve. -/
public theorem Layout.cut_field [Finite Idx] (S : Layout Idx) (c : IsCompact T)
    (m : T ⊆ S.core) : ∃ (s : ℝ) (B : ℂ → ℂ), CutField S T s B := by
  obtain ⟨χ,h⟩ := S.inner
  have i : T ∪ S.middle ⊆ S.region :=
    union_subset (fun _ j => (m j).1) S.middle_in
  obtain ⟨s,l⟩ := S.cover.floor_on S.domain (c.union S.middle_compact) i
  obtain ⟨R,p,q⟩ := S.cover.below S.domain S.holes_compact s
  exact ⟨s,masked S.proj s χ,h.smooth_mask s,⟨R,p,fun z j => masked_zero (q z j).2 χ⟩,
    fun _ j => h.off s j,fun _ j => h.on_core s j,
    fun _ j => h.near_target (m j) (l _ (.inl j)),h.lower (fun _ j => l _ (.inr j))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
