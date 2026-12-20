module

public import MandelbrotArea.SurgeryRootFloorControlledHit
public import MandelbrotArea.SurgeryRootFloorBranchSelection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Moving a contact back one block with two derivative bounds
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- A contact in a short disk with order lying strictly before
the last block. Both its order and its endpoint have a controlled
derivative even if no estimate is known elsewhere. -/
@[expose] public def OlderHit (c y : ℂ) (t n : ℕ) (R : ℝ) :=
  ∃ l ≤ n, ‖dyn c l‖ ≤ 8*‖dyn c n‖ ∧
    ∃ k < l, t < n-k ∧ ‖dyn c k‖ ≤ 8*‖dyn c l‖ ∧ dist (critical k c) y ≤ R ∧
      ∃ d ≤ R, ∃ g z, Hit c l k d g z

public theorem older_hit (e : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ {c y : ℂ} {n t : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → CappedSegments c y t n r →
      ¬ WideFlat.Return c y (t+1) r ε → dist (critical n c) y ≤ β*r →
      ¬ Backward.Inverse c (critical n c) c n (β*r) → OlderHit c y t n r := by
  obtain ⟨C,M,Z⟩ := capped_total e
  let α : ℝ := 1/2000000000
  have a : 0 < α := by unfold α; norm_num
  have V : 2000000000*α = 1 := by unfold α; norm_num
  let β := α/(4*C)
  have u : 0 < C := by linarith only [M]
  have v : 0 < β := by unfold β; positivity
  have w : β ≤ α := by
    unfold β
    exact div_le_self a.le (by linarith only [M])
  have q : β ≤ 1/2 := by linarith only [w,V]
  refine ⟨β,v,by linarith only [q],?_⟩
  intro c y n t r s p L F g B
  have P : 2000000000*(α*r) = r := by rw [← mul_assoc,V,one_mul]
  have A := mul_le_mul_of_nonneg_right w p.le
  have Y := g.trans A
  obtain ⟨l,o,j,d,D,X,T,E⟩ := select_from_mass s (mul_pos a p) M
    (fun z ↦ Z s p P.le L F Y z)
  have W := L.last (by linarith only [Y,P,p]) o j
  have N : ¬ Backward.Inverse c (critical l c) c l d := by
    intro H
    apply B
    refine link_inverse s o W H v q ?_
    apply le_of_mul_le_mul_left _ u
    apply le_of_eq
    calc
      _ = α*r*‖dyn c l‖ := by unfold β; field_simp
      _ = _ := by rw [← X, mul_assoc C d]

  obtain ⟨k,b,Q,D₀,O,f,z,J⟩ := controlled_hit s D N
  have d₁ := dist_nonneg (x:=critical l c) (y:=critical n c)
  have m : t < n-k := lt_of_not_ge fun h ↦
    (J.interior.trans_le O).not_ge (E k b h)
  refine ⟨l,o,single_slope W s p o (by linarith only [T,D,P,p]),k,b,m,Q,?_,
    D₀,by linarith only [P,T,d₁,p,O],f,z,J⟩
  linarith only [J.interior,O,T,Y,P,p,dist_triangle (critical k c) (critical l c) y,
    dist_triangle (critical l c) (critical n c) y]

end
end MandelbrotArea.Periods.Surgery.RootFloor
