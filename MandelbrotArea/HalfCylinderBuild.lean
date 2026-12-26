module

public import MandelbrotArea.HalfCylinderLayout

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

/-!
# Constructing all embedded cylinders from a projection and physical collars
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

/-- Starting from physical collars in the exterior, use one lift
per label. No half-strip disjointness or injectivity is assumed. -/
public theorem Collars.layout (s₀ : Collars U 𝒞 Rₛ eₛ)
    (p₀ : Projection U P) (o : IsOpen U)
    (eq : Uᶜ = ⋃ i, 𝒞 i '' closedBall (0:ℂ) 1) :
    ∃ S : Layout Idx, S.region = U ∧ S.proj = P ∧ S.chart = 𝒞 ∧
      S.radius = Rₛ ∧ S.height = eₛ := by
  choose u a using fun i => (s₀.port i).has_lift p₀ o
  have t (i : Idx) : ∃ L R : ℂ, ∃ k : ℝ, ∃ g : ℂ → ℂ, Circuit P (u i) (eₛ i) L R k g := by
    obtain ⟨j,m,_⟩ := s₀.third i i
    exact (a i).has_circuit (s₀.port i) p₀ o (a j).toBank
      ((a i).different (a j) (s₀.separate m))
  choose L₀ R₀ k g f₀ using t
  exact ⟨⟨U,P,𝒞,Rₛ,eₛ,o,p₀,s₀,eq,u,L₀,R₀,k,g,a,f₀⟩,rfl,rfl,rfl,rfl,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
