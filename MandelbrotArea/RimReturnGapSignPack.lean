module

public import MandelbrotArea.RimReturnGapSignDistance
import Ray.Analytic.Log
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
# Only finitely many sign positions admit a comparable omitted branch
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Supported (c : ℂ) (R : ℝ) (Y : ℂ → ℂ) (i : ℕ) (T : ℝ) :=
  Reference c R (critical i) (fun x ↦ (quad x)^[i] (Y x)) T

public lemma once (h : critical i a = -(quad a)^[i] (Y a)) (l : i < j) :
    critical j a = (quad a)^[j] (Y a) := by
  rw [critical_eq] at h ⊢
  apply Coupled.after (i:=i+1) _ l
  rw [iterate_succ_apply',iterate_succ_apply',h,quad,quad,neg_sq]

public theorem reference_count (t : 1 ≤ T) (e : 1 ≤ B)
    (H : Core c R r D (2*B)) (b : r ≤ B*D) (v : clear c R k) (g : Pull c R k Y)
    (u : ∀ i ∈ I, i < k ∧ Sign c r Y i ∧ Supported c R Y i T) :
    (I.card:ℝ) ≤ (4*separation (2*B) T*B)^2 := by
  choose! X w F using fun i a ↦ (u i a).2.1
  let S := separation (2*B) T
  have p := H.pos
  have q : 1 ≤ S := separation_one _ t
  have U (i) (x : i ∈ I) (j) (y : j ∈ I) (l : i < j) :
      D ≤ S*dist (X i) (X j) := by
    have J := (u j y).1
    exact distance H t (w j y) (w i x) (fun z _ ↦ (critical_entire j).analyticAt z)
      (Coupled.shift g J.le).ana (fun _ m ↦ v _ m _ J) (fun _ m ↦ g.simple_root J m)
      (u j y).2.2 (F j y) (once (F i x) l)
  have T₀ := one_pos.trans_le e
  have E : ∑ _i ∈ I, D^2 ≤ (4*S*(B*D))^2 := by
    apply Gap.pack (X:=fun i ↦ X i-c) (W:=fun _ ↦ D) (by positivity)
      (zero_le_one.trans q) (fun _ _ ↦ p.le)
    · intro i m
      rw [← dist_eq_norm]
      exact (mem_closedBall.mp (w i m)).trans b
    · intro _ _
      rw [← mul_assoc]
      exact le_mul_of_one_le_left p.le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) q) e)
    intro i m j n l
    rw [dist_sub_right]
    rcases lt_or_gt_of_ne l with h|h
    · exact U i m j n h
    rw [dist_comm]
    exact U j n i m h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  rw [← mul_pow,mul_assoc (4*S)]
  simpa using E

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
