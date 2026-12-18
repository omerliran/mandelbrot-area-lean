module

public import MandelbrotArea.SurgeryLocalProductMidpoint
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
# A local inverse test at nearby critical targets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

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

public theorem lift (p : 0 < R)
    (h : ∀ i < m, dist (critical i c) ((quad c)^[m] z) < R →
        Backward.Inverse c (critical i c) c i (R/2))
    (w : ∀ i < m, dist (critical i c) ((quad c)^[m] z) < R →
        10000*R < dist ((quad c)^[m-i] z) c * ‖dyn c i‖) :
    Backward.Inverse c ((quad c)^[m] z) z m R := by
  have e : ∀ i ≤ m, Backward.Inverse c ((quad c)^[m] z) ((quad c)^[m-i] z) i R := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ i ih =>
      intro t
      obtain ⟨g,G,b⟩ := ih (by omega)
      apply Backward.advance G
      · rw [b,show m-i=m-(i+1)+1 by omega,iterate_succ_apply']
      intro hit
      have l := Blocks.Meet.target (c:=c) (n:=m) (z:=z) (g:=g) (i:=i) (R:=R)
        ⟨by omega,G,b,hit⟩
      obtain ⟨v,u,j⟩ := hit
      obtain ⟨f,F,a⟩ := h i t l
      have q := midpoint G F u (j.trans a.symm)
      rw [a,b] at q
      exact (w i t l).not_ge q
  simpa only [Nat.sub_self,iterate_zero_apply] using e m le_rfl

@[expose] public def Allowed (c y : ℂ) (n : ℕ) (r T : ℝ) :=
  ∀ i j, i+j < n → dist (critical i c) y ≤ T → r ≤ ‖critical j c‖^2 * ‖dyn c i‖

public theorem family (h : Allowed c y n r T) (t : m ≤ n)
    (p : 0 < R) (w : 10000*R < r) (d : dist (critical m c) y + 2*R ≤ T) :
    Backward.Inverse c (critical m c) c m R := by
  induction m using Nat.strong_induction_on generalizing R with
  | h m ih =>
    rw [critical_eq] at d ⊢
    apply lift p
    · intro i l b
      apply ih i l (by omega) (half_pos p) (by linarith only [p,w])
      linarith only [dist_triangle (critical i c) ((quad c)^[m] c) y,b,d]
    intro i l b
    rw [show m-i=m-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
      add_sub_cancel_right,norm_pow,← critical_eq]
    exact w.trans_le (h _ _ (by omega) (by
      linarith only [dist_triangle (critical i c) ((quad c)^[m] c) y,b,d,p]))

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
