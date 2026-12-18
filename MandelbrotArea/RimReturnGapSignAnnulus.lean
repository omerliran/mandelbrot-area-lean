module

public import MandelbrotArea.RimReturnGapSignSparse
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
# An empty annulus at all smaller depths of an exposed sign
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

public lemma Exposed.hits (h : Exposed c k R r Y i T) (v : clear c R k) (g : Pull c R k Y)
    (o : 0 < R) (l : 0 < j) (p : j ≤ k-i) (w : Pull c R j W)
    (P : ‖(quad c)^[i] (Y c)‖ ≤ T*‖W c‖) (Q : ‖W c‖ ≤ T*‖(quad c)^[i] (Y c)‖) :
    j = k-i ∧ ((quad c)^[i] (Y c) = W c ∨ ∃ x ∈ ball c R, critical i x = W x) := by
  have K := h.1
  have U := Coupled.shift g K.le
  have A : (quad c)^[i] (Y c) = W c ∨ ∃ x ∈ ball c R, critical i x = W x := by
    by_contra! u
    apply h.2.2
    refine ⟨W,w.ana,fun _ m ↦ w.simple_root l m,u.2,?_,P,Q⟩
    intro x a₀ E
    exact u.1 ((agreement v a₀ (Nat.sub_le _ _) (p.trans (Nat.sub_le _ _)) U w E).2
      (mem_ball_self o))
  refine ⟨p.eq_or_lt.resolve_right ?_,A⟩
  intro e
  rcases A with E|⟨x,a₀,F⟩
  · exact e.ne ((agreement v (mem_ball_self o) (p.trans (Nat.sub_le _ _)) (Nat.sub_le _ _)
      w U E.symm).1)
  apply v _ a₀ (i+j) (by omega)
  rw [← critical_split,F]
  exact w.ends _ a₀

public theorem Exposed.annulus (h : Exposed c k R r Y i T) (v : clear c R k)
    (g : Pull c R k Y) (o : 0 < R) (l : j < k-i) (w : (quad c)^[j] z = 0) :
    T*‖z‖ < ‖(quad c)^[i] (Y c)‖ ∨ T*‖(quad c)^[i] (Y c)‖ < ‖z‖ := by
  have b := mem_ball_self (x:=c) o
  rcases j.eq_zero_or_pos with rfl|p
  · change z = 0 at w
    left
    rw [w,norm_zero,mul_zero]
    exact norm_pos_iff.mpr (g.simple_root h.1 b)
  obtain ⟨W,X,rfl⟩ := Punctures.extend v b (l.le.trans (Nat.sub_le _ _)) w
  by_contra! t
  exact l.ne (h.hits v g o p l.le X t.1 t.2).1

public theorem Exposed.scale (h : Exposed c k R r Y i T) (v : clear c R k)
    (g : Pull c R k Y) (o : 0 < R) (l : i < j) (p : j ≤ k) :
    T*‖(quad c)^[j] (Y c)‖ < ‖(quad c)^[i] (Y c)‖ ∨
      T*‖(quad c)^[i] (Y c)‖ < ‖(quad c)^[j] (Y c)‖ :=
  h.annulus v g o (show k-j < k-i by omega) ((Coupled.shift g p).ends _ (mem_ball_self o))

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
