module

public import MandelbrotArea.RimReturnGapCoupledPeriod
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
# Every earlier prefix avoids the matched branch throughout a disk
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {X Y Z : ℂ → ℂ}

/-- The two branches stay apart at the given depth throughout
the inner parameter disk. -/
@[expose] public def Apart (c : ℂ) (r : ℝ) (j : ℕ) (Y : ℂ → ℂ) : Prop :=
  ∀ a ∈ ball c r, critical j a ≠ (quad a)^[j] (Y a)

public lemma after (e : (quad c)^[i] x = (quad c)^[i] y) (l : i ≤ j) :
    (quad c)^[j] x = (quad c)^[j] y := by
  rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,e]

public lemma Apart.earlier (h : Apart c r j Y) (l : i ≤ j) : Apart c r i Y := by
  intro a b t
  rw [critical_eq] at t
  apply h a b
  rw [critical_eq]
  exact after t l

public lemma pull_hit (v : clear c R k) (p : 0 < R)
    (u : (1+δ)*dist a c ≤ R) (l : j ≤ k)
    (G : Pull c R k Y) (b : a ∈ ball c R)
    (e : critical j a = (quad a)^[j] (Y a)) :
    ∃ x, Diagonal c x k δ ∧ (quad c)^[j] x = (quad c)^[j] (Y c) := by
  rw [critical_eq] at e
  have D := after e l
  obtain ⟨X,H,P⟩ := Punctures.extend v b le_rfl (D.trans (G.ends _ b))
  refine ⟨_,⟨a,R,X,p,v,u,H,rfl,P⟩,?_⟩
  exact (Pull.unique (shift H l) (shift G l) v (Nat.sub_le _ _) b
    (by rw [P]; exact e)) (mem_ball_self p)

public theorem away (s : c ∉ attracting) (f : ¬Ample c) (p : 0 < δ)
    (u : 1 ≤ T) (a : 0 < η) (b : η < 1) (v : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {j n : ℕ} {L R r : ℝ} {Y : ℂ → ℂ},
      Guided c n k L η → clear c R k → 0 < r → (1+δ)*r ≤ R →
      Pull c R k Y → Matched c (Y c) k L η → j < k →
      ‖critical j c‖ ≤ T*L → ε ≤ ‖dyn c (j+1)‖ → Apart c r (j+1) Y := by
  filter_upwards [loss s f p u a b v] with k h
  intro j n L R r Y H U O D g m l q P z t e
  have V : (1+δ)*dist z c < R :=
    (mul_lt_mul_of_pos_left (mem_ball.mp t) (by positivity : 0 < 1+δ)).trans_le D
  have W : z ∈ ball c R := mem_ball.mpr (by
    linarith only [V,mul_nonneg p.le (dist_nonneg (x:=z) (y:=c))])
  obtain ⟨x,F,A⟩ := pull_hit U ((mul_pos (by positivity : 0 < 1+δ) O).trans_le D)
    V.le l g W e
  exact (h H F m l q A).not_ge P

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
