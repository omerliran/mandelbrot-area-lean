module

public import MandelbrotArea.SurgeryRootFloorForceEarlier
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
# A failed visit in the initial block with a uniform derivative bound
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

public lemma before_cap (a : n+1 ≤ b*t) (w : t ≤ i)
    (d : timed c i ≤ 516*timed c n) (e : ‖y‖*‖dyn c n‖ ≤ K) :
    ‖y‖*‖dyn c i‖ ≤ (516*b)*K := by
  have j : (n:ℝ)+1 ≤ b*((i:ℝ)+1) := by
    exact_mod_cast (a.trans (Nat.mul_le_mul_left b (Nat.le_succ_of_le w)))
  have h : ‖dyn c i‖ ≤ (516*b)*‖dyn c n‖ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    unfold timed at d
    linarith only [d,mul_le_mul_of_nonneg_right j (norm_nonneg (dyn c n))]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e (by positivity))

public lemma weighted_step (h : timed c i ≤ 516*timed c n)
    (l : timed c j ≤ 516^b*timed c i) :
    timed c j ≤ 516^(b+1)*timed c n := by
  rw [pow_succ,mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- One earlier failure in the tested prefix with a uniform
derivative bound. The derivative scale refers to the original n. -/
public theorem prefix_failure (b : ℕ) (K : ℝ) (u : 0 < δ) (v : δ ≤ 1/4) :
    ∃ γ D : ℝ, 0 < γ ∧ γ ≤ δ ∧ 0 < D ∧
      ∀ {c y : ℂ} {t n : ℕ}, c ∉ attracting → 0 < ‖y‖ → n+1 ≤ b*t →
        (∀ i < t, ‖y‖ ≤ ‖critical i c‖) →
        ‖y‖*‖dyn c n‖ ≤ K → MissesScore c t n D →
        dist (critical n c) y ≤ γ*‖y‖ →
        ¬ Backward.Inverse c (critical n c) c n (γ*‖y‖) →
        ∃ i < t, i < n ∧ timed c i ≤ 516^b*timed c n ∧
          Unprotected c y (δ*‖y‖) i := by
  induction b generalizing K with
  | zero =>
    refine ⟨δ,1,u,le_rfl,one_pos,?_⟩
    intro c y t n _ _ I
    simp at I
  | succ b ih =>
    obtain ⟨μ,T,o,l,t₀,G⟩ := ih (516*((b+1:ℕ):ℝ)*K)
    obtain ⟨γ,D,x,z,p,H⟩ := force_earlier (b+1) K o (l.trans v)
    refine ⟨γ,max D T,x,z.trans l,p.trans_le (le_max_left ..),?_⟩
    intro c y t n s r I f k M m B
    obtain ⟨i,h,W,Q,V⟩ := H s r I f k (M.trim le_rfl (le_max_left ..)) m B
    by_cases e : i < t
    · refine ⟨i,e,h,Q.trans ?_,V.mono (mul_le_mul_of_nonneg_right l r.le)⟩
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero b)) (timed_nonneg ..)
    have A := before_cap I (le_of_not_gt e) Q k
    rw [Nat.succ_mul] at I
    obtain ⟨j,w,q,Y,Z⟩ := G s r (by omega) f A
      (M.trim h.le (le_max_right ..)) V.1.le V.2
    exact ⟨j,w,q.trans h,weighted_step Q Y,Z⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
