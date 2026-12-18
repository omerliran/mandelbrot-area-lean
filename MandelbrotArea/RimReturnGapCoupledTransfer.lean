module

public import MandelbrotArea.RimReturnGapCoupledAvoid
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
# A uniform comparison along every prefix preceding a separated visit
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

public theorem Apart.tracked (h : Apart c R j Y) (l : j ≤ k)
    (v : clear c R k) (g : Pull c R k Y) (m : Matched c (Y c) k L η)
    (p : 0 < η) (q : η < 1) (H : Core c R r D B) (a₀ : a ∈ closedBall c r) :
    Tracks a (Y a) j (Punctures.cost B (9*stretch (1-η))) := by
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp a₀))
  have b : 1 ≤ 9*stretch (1-η) := by linarith only [stretch_one p q]
  intro i u
  have t := u.trans_le l
  have V := carry (f:=critical i) (g:=fun z ↦ (quad z)^[i] (Y z)) H o a₀ b
    (fun x _ ↦ (critical_entire i).analyticAt x) (shift g t.le).ana
    (fun _ w ↦ v _ w i t) (fun _ w ↦ g.simple_root t w)
    (fun _ w ↦ h.earlier u.le _ w)
  exact ⟨V.upper (m.values i t).1,V.lower (m.values i t).2⟩

@[expose] public def factor (B η : ℝ) :=
  9*stretch (1-η)*Punctures.cost B (Punctures.cost B (9*stretch (1-η)))

public lemma factor_one (B : ℝ) (p : 0 < η) (q : η < 1) : 1 ≤ factor B η := by
  have w : 1 ≤ 9*stretch (1-η) := by linarith only [stretch_one p q]
  exact one_le_mul_of_one_le_of_one_le w (cost_one (cost_one w B) B)

/-- The marked branch need not be the matched one. The constants do
not involve the return radius or the size of the derivative floor. -/
public theorem Apart.contact (h : Apart c R j Y) (l : j ≤ k)
    (v : clear c R k) (g : Pull c R k Y) (m : Matched c (Y c) k L η)
    (p : 0 < η) (q : η < 1) (H : Core c R r D B) (a₀ : a ∈ closedBall c r)
    (w : Pull c R k X) (e : X a = a) :
    Tracks c (X c) j (factor B η) := by
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp a₀))
  have b : 1 ≤ 9*stretch (1-η) := by linarith only [stretch_one p q]
  have d := cost_one b B
  have s := h.tracked l v g m p q H a₀
  intro i u
  have t := u.trans_le l
  have A : ∀ z ∈ ball c R, (quad z)^[i] (X z) ≠ (quad z)^[i] (Y z) := by
    intro z y a₁
    have J := Pull.unique (shift w t.le) (shift g t.le) v (Nat.sub_le _ _) y a₁ (H.inside a₀)
    apply h.earlier u.le _ (H.inside a₀)
    rw [critical_eq]
    simpa only [e] using J
  have V := carry H a₀ o d (shift w t.le).ana (shift g t.le).ana
    (fun _ b ↦ w.simple_root t b) (fun _ b ↦ g.simple_root t b) A
  rw [e,← critical_eq] at V
  obtain ⟨P,Q⟩ := s i u
  obtain ⟨S,T⟩ := m.values i t
  constructor
  · exact S.trans ((mul_le_mul_of_nonneg_left (V.lower Q) (zero_le_one.trans b)).trans_eq
      (mul_assoc _ _ _).symm)
  apply (V.upper P).trans
  rw [factor,mul_comm (9*stretch _),mul_assoc]
  exact mul_le_mul_of_nonneg_left T (zero_le_one.trans (cost_one d B))

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
