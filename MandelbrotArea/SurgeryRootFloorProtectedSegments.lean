module

public import MandelbrotArea.SurgeryRootFloorProtected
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
# Lifting short segments past protected contacts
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


/-- No branch of short length can hit the critical value inside
the specified disks at visits near y. -/
@[expose] public def ContactFree (c y : ℂ) (t n : ℕ) (R : ℝ) : Prop :=
  ∀ {j k : ℕ} {d : ℝ} {g : ℂ → ℂ} {z : ℂ}, j ≤ n → dist (critical j c) y ≤ R →
    k < t → d ≤ R → ¬ Hit c j k d g z

public lemma ContactFree.segments (h : ContactFree c y t n R) (p : 0 < R) :
    Segments c y t n R := by
  intro j l g m o d
  by_contra no
  obtain ⟨k,r,f,z,F⟩ := ContactsAtScale.first p o no
  exact h l g (r.trans_le d) le_rfl F

/-- An early contact would pull back through c to a point at least
‖y‖² away. Koebe growth on the protected inverse forbids this. -/
public theorem protected_free (p : 0 < δ) (v : δ ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ δ ∧ ∀ {c y : ℂ} {t n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Protected c y t (δ*‖y‖) → ContactFree c y t n (α*‖y‖) := by
  have P := zero_lt_one.trans_le Span.scale_one
  let β := 1/(64*scaleCost)
  have b : 0 < β := by unfold β; positivity
  have B : 64*scaleCost*β = 1 := by unfold β; field_simp
  have e : β ≤ 1/2 := by
    linarith only [B,mul_le_mul_of_nonneg_right Span.scale_one b.le]
  let α := δ*β/2
  have V : 0 < α := by unfold α; positivity
  have G : 2*α < δ := by
    unfold α
    linarith only [p,mul_le_mul_of_nonneg_left e p.le]
  refine ⟨α,V,by linarith only [V,G],?_⟩
  intro c y t n s u h a j k d g z l w r D F
  have m := F.prior
  have Y : dist (critical k c) y < δ*‖y‖ := by
    linarith only [w,D,F.interior,dist_triangle (critical k c) (critical j c) y,
      mul_lt_mul_of_pos_right G u]
  have A := h k (by omega)
  have W := mul_le_of_le_one_left u.le v
  have U : ‖critical k c‖ ≤ 2*‖y‖ := by
    rw [dist_eq_norm] at Y
    linarith only [W,Y,norm_le_norm_sub_add (critical k c) y]
  have Z := reflected_small s F (a k r Y) (W.trans A) (η:=β)
    (by unfold α at D; linarith only [D,mul_pos (mul_pos p b) u]) e
  linarith only [Z,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) U 2)
    (mul_pos P b).le,congrArg (fun x : ℝ ↦ x*‖y‖^2) B,
    pow_le_pow_left₀ u.le (h (j-k-1) (by omega)) 2]

end
end MandelbrotArea.Periods.Surgery.RootFloor
