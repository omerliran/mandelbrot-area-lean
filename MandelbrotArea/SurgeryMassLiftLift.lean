module

public import MandelbrotArea.SurgeryMassLiftBlock
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The cumulative inverse derivative estimate gives a controlled lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift

public theorem Paid.lift (p : 0 < ε) (u : ε ≤ 1/8)
    (X : Paid c y n m A L) (s : c ∉ attracting) (v : 0 < L) (w : n ≤ q*m)
    (b : (quad c)^[n] z = y) :
    Stop c y z n ε L ∨ Backward.Inverse c y z n (L*(ε/2)^q) := by
  have aux (q : ℕ) : Stop c y z n ε L ∨ ShortLift.Along c y z n (min n (q*m)) (L*(ε/2)^q) := by
    induction q with
    | zero =>
      right
      rw [Nat.zero_mul,min_eq_right (Nat.zero_le _),ShortLift.Along,Nat.sub_zero,b,pow_zero,mul_one]
      exact Backward.trivial_inverse _ v
    | succ q ih =>
      rcases ih with h|h
      · exact Or.inl h
      let R := L*(ε/2)^q
      have t : 0 < R := by unfold R; positivity
      have a : R ≤ L := mul_le_of_le_one_right v.le (pow_le_one₀
        (half_pos p).le (by linarith only [u]))
      rw [pow_succ,← mul_assoc,Nat.succ_mul]
      refine X.block s p u t a (min_le_left _ _) (by omega) (by omega) h
        le_rfl (le_add_of_nonneg_right (mul_nonneg (mul_pos X.pos t).le (nonneg _ _ _ _)))
  simpa only [min_eq_left w,ShortLift.Along,Nat.sub_self,iterate_zero_apply] using aux q

public lemma Paid.early (s : c ∉ attracting) (X : Paid c y n m A L) (h : i < n)
    (g : dist (critical i c) y < L) (w : 64*r^2*‖dyn c i‖ < L) :
    ∀ k < m, r ≤ ‖critical k c‖ := by
  intro k l
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s i).nonzero)
  linarith only [X.clear k l,w,show 0 ≤ r^2*‖dyn c i‖ by positivity,
    mul_le_mul_of_nonneg_right (X.floor s h g) (sq_nonneg ‖critical k c‖)]

public theorem Paid.stop (F : ShortLift.Control q K C)
    (s : c ∉ attracting) (p : 0 < d) (t : dist x z ≤ K*d)
    (w : ∀ i < n, ∀ y, (quad c)^[i] y = 0 → d ≤ dist z y)
    (X : Paid c y n m A L) (v : 0 < ε) (h : ε ≤ 1/8) (u : 256*ε*C^2 < 1)
    (e : Stop c y z n ε L)
    (r : ∀ i < n, dist (critical i c) y < L → n ≤ q*m+(i+1)) :
    dist ((quad c)^[n] x) y ≤ 2*L ∧ d*‖deriv ((quad c)^[n]) x‖ ≤ L := by
  obtain ⟨i,j,R,g,b,d',a,o,z'⟩ := e.data
  have e' : dist (critical i c) y < L := by
    linarith only [a,b,d',mul_le_mul_of_nonneg_right h b.le]
  have l : i < n := by omega
  have k := r i l e'
  obtain ⟨t',f,y',j'⟩ := ShortLift.width v b (norm_pos_iff.mpr (no_short_of_out s i).nonzero) u z'
  have a' := Paid.early s X l e' (j'.trans_le d')
  obtain ⟨p',t''⟩ := F (n:=j) s f p t (fun i a ↦ w i (by omega)) (by omega) a' y'
  obtain ⟨m',u'⟩ := ShortLift.join o j' p p' t'' g
  exact ⟨by linarith only [dist_triangle ((quad c)^[n] x) (critical i c) y,m',d',e'],
    u'.trans d'⟩

end MassLift

end
end MandelbrotArea.Periods.Surgery
