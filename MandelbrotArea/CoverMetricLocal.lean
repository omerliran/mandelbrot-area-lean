module

public import MandelbrotArea.CoverMetricPull
public import MandelbrotArea.CoverMetricSheet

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

/-!
# Local holomorphic coordinates for the density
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


/-- A local holomorphic inverse gives the metric by multiplication. -/
public theorem Branch.metric (d : Branch P V v) (p₀ : Projection U P) (o : IsOpen U)
    (q : IsOpen V) (i : z ∈ V) :
    density P z = diskDensity (v z) * ‖deriv v z‖ := by
  have h := p₀.metric o (d.into i)
  rw [d.right _ i] at h
  rw [← h,mul_assoc,← norm_mul,d.deriv_eq p₀ q i,norm_one,mul_one]

/-- A local coordinate for the metric centered at the chosen point.
After recentering it need not be a section of the initial projection. -/
public theorem Projection.centered (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = 0 ∧ deriv g z ≠ 0 ∧
      ∀ᶠ x in 𝓝 z, density P x = diskDensity (g x) * ‖deriv g x‖ := by
  obtain ⟨V,v,q,m,-,d⟩ := p₀.local_section o i
  have b := mem_ball_zero_iff.mp (d.into m)
  let h := mobius (v z)
  have a : AnalyticOnNhd ℂ h disk :=
    fun _ t => (contDiffAt_mobius (n := ⊤) b (mem_ball_zero_iff.mp t)).analyticAt
  have r : DiskMap h disk := DiskMap.of_bij a (bijOn_mobius b)
  have s : ∀ᶠ x in 𝓝 z, density P x = diskDensity ((h ∘ v) x) * ‖deriv (h ∘ v) x‖ := by
    filter_upwards [q.mem_nhds m] with x j
    rw [d.metric p₀ o q j,comp_apply,deriv_comp x (a _ (d.into j)).differentiableAt
      (d.analytic _ j).differentiableAt,norm_mul,← mul_assoc,disk_isometry r (d.into j)]
  refine ⟨h ∘ v,(a _ (d.into m)).comp (d.analytic _ m),mobius_self,?_,s⟩
  intro e
  have y := s.self_of_nhds
  rw [e,norm_zero,mul_zero] at y
  exact (p₀.positive o i).ne' y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
