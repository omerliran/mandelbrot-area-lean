module

public import MandelbrotArea.StripFluxTile
public import MandelbrotArea.StripFluxTrim
public import MandelbrotArea.StripFluxSeam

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

/-!
# Cancellation on the two sides of the truncated strip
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

/-- The matching vertical edges cancel. Vanishing on a lower band
eliminates the bottom integral. -/
public theorem window_flux (hp : 0 ≤ p) (h : 0 < η)
    (a : ∀ z ∈ band 1, ContDiffAt ℝ 1 G z)
    (d : ∀ z ∈ band η, G z = 0)
    (b : ∀ z ∈ band 1, G (z + (p:ℂ)) = G z) :
    (∫ z in window p (1/2), Faber.bar G z) =
      Complex.I * (∫ t in (0:ℝ)..p, G (hline (1/2) t)) := by
  obtain ⟨s,j,k⟩ := exists_between (lt_min h (show (0:ℝ) < 1/2 by norm_num))
  have m := lt_min_iff.mp k
  have low (t : ℝ) : G (hline s t) = 0 := d _ (hline_in ⟨j,m.1⟩ t)
  have side : (∫ y in s..(1/2:ℝ), G (hline y p)) = ∫ y in s..(1/2:ℝ), G (hline y 0) := by
    apply intervalIntegral.integral_congr
    intro y l
    rw [uIcc_of_le m.2.le] at l
    have e : hline y p = hline y 0 + (p:ℂ) := by simp [hline,add_comm]
    change G (hline y p) = G (hline y 0)
    rw [e,b _ (hline_in ⟨j.trans_le l.1,l.2.trans_lt (by norm_num)⟩ 0)]
  rw [trim_low p m.1 d,trimWindow_integral j,tile_divergence hp j m.2.le a,side,
    add_sub_cancel_right,intervalIntegral.integral_const_mul]
  simp [low]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
