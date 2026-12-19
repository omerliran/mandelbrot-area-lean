module

public import MandelbrotArea.RimReturnExteriorEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Choosing one inverse for each exterior return domain
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Domains
variable {D : ↑(domains c r U)}

/-- The first-return time and the inverse over the wider disk. -/
public def time (D : ↑(domains c r U)) := D.property.choose
public def map (D : ↑(domains c r U)) := D.property.choose_spec.choose

public lemma spec (D : ↑(domains c r U)) :
    Branch c r U (time D) (map D) ∧ D.val = map D '' U :=
  D.property.choose_spec.choose_spec

public lemma apart {A B : ↑(domains c r U)} (j : A ≠ B) : Disjoint A.val B.val :=
  separated c r U A.property B.property (fun e ↦ j (Subtype.ext e))

public lemma branches {A B : ↑(domains c r U)} (j : A ≠ B) (v : E ⊆ U) :
    Disjoint (map A '' E) (map B '' E) :=
  (apart j).mono (by rw [(spec A).2];exact image_mono v)
    (by rw [(spec B).2];exact image_mono v)

public lemma measurable (D : ↑(domains c r U)) (m : MeasurableSet E) (t : E ⊆ U) :
    MeasurableSet (map D '' E) := by
  have y := t.trans (spec D).1.span
  exact m.image_of_continuousOn_injOn ((spec D).1.inv.ana.continuousOn.mono y)
    ((spec D).1.inv.inj.mono y)

public lemma inside (D : ↑(domains c r U)) (t : E ⊆ U) :
    map D '' E ⊆ ringSet r U :=
  (image_mono t).trans (spec D).1.contained

public lemma represents (h : Branch c r U k ψ) (m : z ∈ ψ '' U)
    (a : (quad c)^[k] z ∈ E) : ∃ D : ↑(domains c r U), z ∈ map D '' E := by
  let D : ↑(domains c r U) := ⟨ψ '' U,k,ψ,h,rfl⟩
  have w : z ∈ D.val := m
  rw [(spec D).2] at w
  have b := h.unique (spec D).1 m w
  rw [b] at a
  exact ⟨D,_,a,((spec D).1.back w).2⟩

@[expose] public def inner (D : ↑(domains c r U)) := ball (map D 0) (width r (map D)/4)

public lemma inner_subset (D : ↑(domains c r U)) : inner D ⊆ D.val := by
  rw [(spec D).2]
  exact (spec D).1.inner

public lemma near (m : y ∈ window r U (map D)) :
    clearance r U y ≤ 2*clearance r U (map D 0) ∧
    2*clearance r U (map D 0) ≤ 3*clearance r U y := by
  have t : dist y (map D 0) < clearance r U (map D 0)/4 := mem_ball.mp m
  have a : clearance r U y ≤ clearance r U (map D 0) + dist y (map D 0) :=
    infDist_le_infDist_add_dist
  have b : clearance r U (map D 0) ≤ clearance r U y + dist (map D 0) y :=
    infDist_le_infDist_add_dist
  rw [dist_comm] at b
  constructor <;> linarith only [t,a,b,(spec D).1.clearance_pos]

public lemma disk (m : y ∈ window r U (map D)) : inner D ⊆ ball y (clearance r U y) := by
  intro z w
  apply mem_ball.mpr
  have t : dist y (map D 0) < clearance r U (map D 0)/4 := mem_ball.mp m
  have d : dist z (map D 0) < width r (map D)/4 := mem_ball.mp w
  linarith only [t,d,(near m).2,(spec D).1.space,dist_triangle_right z y (map D 0),
    (spec D).1.clearance_pos]

end Domains

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
