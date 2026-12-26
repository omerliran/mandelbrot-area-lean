module

public import MandelbrotArea.StripWindingFlux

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
# A truncated half-cylinder and its integration rectangle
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

/-- Truncate the lower half-cylinder at a positive height. Keep exactly
one vertical seam in the parameter rectangle. -/
@[expose] public def trimWindow (p s : ℝ) :=
  window p (1/2) ∩ {z : ℂ | s < z.im}

/-- Closed rectangle for the Cartesian divergence theorem. -/
@[expose] public def tile (p s : ℝ) : Set (ℝ × ℝ) := Icc (0,s) (p,1/2)

@[expose] public def xy (t : ℝ × ℝ) : ℂ := hline t.2 t.1

@[simp] public theorem xy_re (t : ℝ × ℝ) : (xy t).re = t.1 := hline_re _ _
@[simp] public theorem xy_im (t : ℝ × ℝ) : (xy t).im = t.2 := hline_im _ _

public theorem xy_eq : xy = Complex.equivRealProdCLM.symm := by
  funext t
  apply Complex.ext <;> simp [xy,hline]

public theorem xy_in (h : 0 < s) {t : ℝ × ℝ} (j : t ∈ tile p s) : xy t ∈ band 1 :=
  ⟨(h.trans_le j.1.2).trans_eq (xy_im _).symm,
    (xy_im _).trans_lt (j.2.2.trans_lt (by norm_num))⟩

public theorem window_meas (p η : ℝ) : MeasurableSet (window p η) :=
  (band_open η).measurableSet.inter
    (Complex.continuous_re.measurable measurableSet_Ico)

public theorem trimWindow_meas (p s : ℝ) : MeasurableSet (trimWindow p s) :=
  (window_meas p _).inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet

public theorem Layout.strip_reg (S : Layout Idx) (i : Idx) :
    AnalyticOnNhd ℂ (S.strip i) (band 1) := (S.turn i).ordered.project_reg S.cover

public theorem Layout.strip_in (S : Layout Idx) (i : Idx) : MapsTo (S.strip i) (band 1) S.region :=
  fun _ h => ((S.turn i).ordered.onto S.cover).le (mem_image_of_mem _ h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
