module

public import MandelbrotArea.SurgeryRootFloorCappedBack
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
# Doubling without any floor on middle visits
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

/-- Protection advances over every fixed number of blocks. A bound
on the derivative at the terminal endpoint replaces all the lower
bounds on intermediate moduli. -/
public theorem protected_score (b : ℕ) (K : ℝ) (u : 0 < δ) (v : δ ≤ 1/4) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ δ ∧ 0 < D ∧
      ∀ {c y : ℂ} {t n : ℕ}, c ∉ attracting → 0 < ‖y‖ → n+1 ≤ b*t →
        (∀ i < t, ‖y‖ ≤ ‖critical i c‖) → Protected c y t (δ*‖y‖) →
        ‖y‖*‖dyn c n‖ ≤ K → dist (critical n c) y ≤ γ*‖y‖ →
        MissesScore c t n D →
        Backward.Inverse c (critical n c) c n (γ*‖y‖) := by
  induction b generalizing K with
  | zero =>
    refine ⟨δ,1,u,le_rfl,one_pos,?_⟩
    intro c y t n _ _ I
    simp at I
  | succ b ih =>
    obtain ⟨μ,D,p,o,a,G⟩ := ih (64*K)
    obtain ⟨α,T,l,j,e,H⟩ := prevent_hits (b+1) (8*K) p (o.trans v)
    obtain ⟨ε,w,N⟩ := radial_no_return l (by linarith only [j,o,v])
    obtain ⟨β,d,q,W⟩ := older_hit w
    have g := mul_le_of_le_one_left l.le q
    refine ⟨β*α,max D T,mul_pos d l,by linarith only [g,j,o,u],
      a.trans_le (le_max_left ..),?_⟩
    intro c y t n s r I f F k m M
    have V : Prevents c y n (8*K) μ α := H s r I f (M.trim le_rfl (le_max_right ..))
    have A := V.segments l j r k (F.mono (mul_pos p r) (mul_le_mul_of_nonneg_right o r.le)
      le_rfl)
    rw [mul_assoc] at m ⊢
    by_contra C
    obtain ⟨i,U,B,z,h⟩ := V.older r l k (W s (mul_pos l r) A (N r f) m C)
    rw [Nat.succ_mul] at I
    exact h (G s r (by omega) f F B (z.trans (mul_le_mul_of_nonneg_right
      (by linarith only [j,p]) r.le)) (M.trim (by omega) (le_max_left ..)))

end
end MandelbrotArea.Periods.Surgery.RootFloor
