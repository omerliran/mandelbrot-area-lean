module

public import MandelbrotArea.StationaryMontel
public import MandelbrotArea.UniformizeLift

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

/-!
# Holomorphic disk projections and their sections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- A holomorphic right inverse in the unit disk. -/
public structure Branch (P : ℂ → ℂ) (V : Set ℂ) (h : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ h V
  into : MapsTo h V disk
  right : ∀ z ∈ V, P (h z) = z

/-- A section on every simply connected open test domain, through
each prescribed point over it. -/
@[expose] public def Sections (U : Set ℂ) (P : ℂ → ℂ) : Prop :=
  ∀ ⦃V : Set ℂ⦄, IsOpen V → IsSimplyConnected V → V ⊆ U →
    ∀ ⦃x⦄, x ∈ disk → P x ∈ V → ∃ h : ℂ → ℂ, Branch P V h ∧ h (P x) = x

/-- Trial maps may initially have values outside the target. -/
public structure Trial (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P disk
  into : MapsTo P disk disk
  fix : P 0 = 0
  sections : Sections U P

/-- A holomorphic disk projection with all the required sections. -/
public structure Projection (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P disk
  onto : P '' disk = U
  sections : Sections U P

/-- The degree-two disk map with critical value c² fixing zero. -/
@[expose] public def twin (c z : ℂ) : ℂ := mobius (c^2) ((mobius c z)^2)

public theorem open_disk : IsOpen disk := isOpen_ball

public theorem center_disk : (0:ℂ) ∈ disk := mem_ball_self one_pos

public theorem Projection.into (p : Projection U P) : MapsTo P disk U :=
  fun _ h => p.onto ▸ mem_image_of_mem P h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
