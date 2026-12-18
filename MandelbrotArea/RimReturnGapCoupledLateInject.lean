module

public import MandelbrotArea.RimReturnGapCoupledInject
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
# Uniform univalence at all late contacts through nondegenerate small visits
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

public lemma margin (d : 0 < δ) (o : 0 < R) (u : (1+δ)*dist a c ≤ R) :
    ∃ r D : ℝ, 0 < D ∧ 0 < r ∧ a ∈ closedBall c r ∧ r ≤ D*(12/δ) ∧
      r+6*D ≤ R ∧ (1+δ/(2+δ))*(r+6*D) ≤ R := by
  let r := R/(1+δ)
  have p : 0 < r := div_pos o (by positivity)
  have b : (1+δ)*r = R := mul_div_cancel₀ _ (by positivity)
  refine ⟨r,δ*r/12,by positivity,p,mem_closedBall.mpr ((le_div_iff₀' (by positivity)).mpr u),
    le_of_eq (by field_simp),?_,?_⟩
  · linarith only [b,mul_pos d p]
  apply le_of_eq
  calc
    _ = (1+δ)*r := by field_simp; ring
    _ = _ := b

public theorem late_univalence (d : 0 < δ) (p : 0 < η) (q : η < 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
    ∀ {T ε : ℝ}, 1 ≤ T → 0 < ε → ∀ᶠ k in atTop,
      ∀ {n j : ℕ} {L : ℝ} {x : ℂ}, Guided c n k L η → Diagonal c x k δ →
        j < k → ‖critical j c‖ ≤ T*L → ε ≤ ‖dyn c (j+1)‖ →
        InjOn ((quad c)^[j+1]) (ball x (α*L^2)) := by
  obtain ⟨α,v,U⟩ := univalence (12/δ) p q
  refine ⟨α,v,?_⟩
  intro c s f T ε t e
  filter_upwards [away s f (div_pos d (by positivity : 0 < 2+δ)) t p q e] with k G
  rintro n j L x h ⟨a,R,X,o,b,m,H,rfl,A⟩ l W F
  obtain ⟨r,D,u,w,B,V,E,I⟩ := margin d o m
  obtain ⟨y,M⟩ := h.matching (fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩))
  obtain ⟨Y,J,rfl⟩ := Punctures.extend b (mem_ball_self o) le_rfl M.zero
  have P := G h b (by positivity : 0 < r+6*D) I J M l W F
  have sub : ball c (r+6*D) ⊆ ball c R := ball_subset_ball E
  exact U u w le_rfl V (fun _ z ↦ b _ (sub z))
    ⟨H.ana.mono sub,fun _ z ↦ H.ends _ (sub z)⟩ B A
    ⟨J.ana.mono sub,fun _ z ↦ J.ends _ (sub z)⟩ h l P M

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
