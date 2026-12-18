module

public import MandelbrotArea.RimReturnGapExtendRich
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Replacing a regular return by a strictly earlier interval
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Regular (c : ℂ) (k : ℕ) (L κ : ℝ) (b : ℕ) (T α ε : ℝ) :=
  ∃ q x, Patch c k q x L κ α ε ∧ dist x c ≤ (T+ε)*L^2 ∧
    Disk c x q L (α/32) ε ∧ High c k L κ b q

public theorem reverse (T : ℝ) (d : 0 < δ) (u : δ ≤ 1) (a : 0 < α) (e : α ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {c : ℂ} {n k b : ℕ} {L κ η : ℝ}, Guided c n k L η →
        Regular c k L κ b T α ε →
        ∃ ξ : ℝ, ξ+2*(α/256) ≤ T ∧ Rich c k L κ (b+1) ξ (α/256) δ := by
  obtain ⟨θ,t,C⟩ := circle T d u (show 0 < α/64 by positivity)
  let ε := min θ (α/256)
  have p : 0 < ε := by unfold ε; positivity
  have v : ε ≤ α/256 := min_le_right _ _
  have w : ε ≤ θ := min_le_left _ _
  refine ⟨ε,p,?_⟩
  rintro c n k b L κ η H ⟨q,x,P,X,D,A⟩
  have P₀ := sq_pos_of_pos H.pos
  have V : L^2 ≤ dist x c := by
    obtain ⟨i,m,_,rfl,Y,G,_⟩ := P.point
    have l := G.short
    have r := G.pos
    rw [← Nat.sub_add_cancel r,square_distance]
    exact pow_le_pow_left₀ H.pos.le (H.earlier _ (by omega)) 2
  let ξ := dist x c/L^2-4*(α/256)
  have B : (ξ+4*(α/256))*L^2 = dist x c := by
    unfold ξ
    rw [sub_add_cancel,div_mul_cancel₀ _ P₀.ne']
  have F : ξ+2*(α/256) ≤ T := by
    apply le_of_mul_le_mul_right _ P₀
    linarith only [B,X,mul_le_mul_of_nonneg_right v P₀.le,mul_pos a P₀]
  refine ⟨ξ,F,?_⟩
  intro z i
  let R := (ξ+z*(α/256))*L^2
  have Z := mul_le_mul_of_nonneg_right i.1 (mul_pos a P₀).le
  have Y := mul_le_mul_of_nonneg_right i.2 (mul_pos a P₀).le
  have R₀ : 0 < R := by
    unfold R
    linarith only [Z,B,V,mul_le_mul_of_nonneg_right e P₀.le,P₀]
  have R₁ : R ≤ T*L^2 := by
    unfold R
    linarith only [Y,mul_le_mul_of_nonneg_right F P₀.le]
  obtain ⟨y,o,g⟩ := inside R₀ (by unfold R;linarith only [Y,B,mul_pos a P₀] : R ≤ dist x c)
  have D' : Disk c y q L (α/64) θ := by
    intro w' l
    apply (D _ (mem_closedBall.mpr ?_)).trans (mul_le_mul_of_nonneg_right w P₀.le)
    unfold R at g
    linarith only [dist_triangle w' y x,g,Z,B,mem_closedBall.mp l,mul_pos a P₀]
  obtain ⟨j,l,O⟩ := C H P.label.1 P.label.2.1 R₀ R₁ o D'
  exact ⟨j,l.le.trans P.label.2.1,O,A.insert P.label l⟩

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
