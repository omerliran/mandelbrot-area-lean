module

public import MandelbrotArea.SignedStopBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The terminal component is determined by the signed record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b x z : ℂ} {M Z K W : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s r t y β β' : ℝ}
  {ω ω' ξ : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {T : Finset (List C(I,ℂ))} {h b₁ d j m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))}
  {ι : DiskFrames (markSet m x P j) D χ}
  {Q : ∀ b ∈ markSet m x P j, DiskRoof (D b) Z}
  {H U J : ℂ → ℂ} {ρ : ℝ}
  {c₀ : List C(I,ℂ) × Set ℂ}

/-- The record has just one terminal component in the auxiliary disk.
Coincident transverse parameters are allowed. -/
public theorem usesRecord.island {B₀ : ∀ b ∈ M, DiskRoof (D b) (rawBad x n)}
    (u : usesRecord E f B₀ C a c₀ s β) (v : usesRecord E f B₀ C a c₀ r β')
    (q : S.AtDisks K D) (i : K ⊆ M)
    (k : M.Finite) (t : rawBad x n ⊆ ⋃ z ∈ M, D z)
    (o : Disjoint E.floorSet (rawBad x n)) (c : HasBranches (rawBad x n) E.floorSet C)
    (d : Recovered x n H (E.physical (E.trimmed (roofExceptions B₀))) U J)
    (j : Projection (punctured (rawPost x n) ρ) H) (l : 0 < ρ)
    (y : rawPost x n ⊆ ball 0 ρ)
    (a₀ : MapsTo (quad x)^[n] (E.start.chart '' E.box) (closedBall 0 ρ))
    (b : MapsTo (quad x)^[n] (D (stopMark c₀.1)) W) (z : W ⊆ closedBall 0 ρ) :
    islandAt H W (U (E.leaf s β)) = islandAt H W (U (E.leaf r β')) := by
  by_cases e : s = r
  · subst r
    rw [u.unique_time v]
  obtain ⟨h,ω,p,m,w⟩ := u
  obtain ⟨g,ω',r,m',w'⟩ := v
  exact p.same_island h g r e q i k t o c m m' (w.trans w'.symm) d j l y a₀ b z

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
