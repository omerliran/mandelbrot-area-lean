module

public import MandelbrotArea.SurgeryEarlySplitAnchor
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
# Transport a weak split to an actual positive gain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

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
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open WideFlat Gap.ContactsAtScale

public structure Pair (c : ℂ) (n i j k : ℕ) (T η ε : ℝ) : Prop where
  time : 2*i < n
  close : dist (critical i c) (critical n c) < ε*‖critical n c‖
  inner : 16*dist (critical i c) (critical n c) ≤ η*‖critical i c‖
  weak : ‖dyn c (i+1)‖ ≤ ε*‖dyn c (n+1)‖
  left : dist (critical j c) (critical n c) < ε*‖critical n c‖
  right : ‖critical n c‖ ≤ T*‖critical k c‖
  right_cap : ‖critical k c‖ ≤ T*‖critical n c‖
  hit : Sweep.Branches.Local c i j k (T/2) η (ε/4)

public theorem pair (b : 1 ≤ B) (e : 0 < ε) :
    ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧ ∀ {c : ℂ} {A δ : ℝ} {q : ℕ},
      InfiniteReturns c → ¬Ample c → 0 < δ → 0 < A → 0 < q →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
        ∀ m : ℕ, n+1 ≤ q*(m+1) → Shield c m ‖critical n c‖ B →
          ∃ i, ∃ j < m, ∃ k, Pair c n i j k T η ε := by
  have B₀ : 1 ≤ 4*B := by linarith only [b]
  obtain ⟨T,η,θ,h,d,w,F⟩ := matched B₀ (show 0 < ε/4 by positivity)
  let K := max T (16*(4*B*Span.scaleCost))
  have H : T ≤ K := le_max_left _ _
  have H' : 16*(4*B*Span.scaleCost) ≤ K := le_max_right _ _
  let μ := min (1/2) (min (ε/4) (η/32))
  have g : 0 < μ := by unfold μ; positivity
  have g₀ : μ ≤ 1/2 := min_le_left _ _
  have g₁ : μ ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have g₂ : μ ≤ η/32 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨2*K,η,by linarith only [h,H],d,?_⟩
  intro c A δ q s u p a v
  filter_upwards [anchor s.exceptional_mem u p a g w v] with n Y
  intro y z m l sh
  obtain ⟨i,L,x,W,V⟩ := Y y z m l
  have P := norm_pos_iff.mpr (s.no_center n)
  have C := dist_triangle (critical i c) (critical n c) 0
  have D := dist_triangle (critical n c) (critical i c) 0
  rw [dist_zero_right,dist_zero_right] at C
  rw [dist_zero_right,dist_zero_right,dist_comm (critical n c)] at D
  have X : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
    linarith only [C,x,mul_le_mul_of_nonneg_right g₀ P.le,P]
  have Z : ‖critical n c‖ ≤ 2*‖critical i c‖ := by
    linarith only [D,x,mul_le_mul_of_nonneg_right g₀ P.le]
  have Q : Shield c (min i m) ‖critical i c‖ (4*B) := by
    rintro y' ⟨j,w',q'⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) X 2,
      sh y' ⟨j,w'.trans (min_le_right _ _),q'⟩]
  obtain ⟨j,J,k,_,U,R⟩ := F s Q (min_le_left _ _) V
  obtain ⟨ρ,f,v',M,_,M',_⟩ := R.lift
  have E := M.interior.trans_le M'
  have G := R.toSplit
  have G' : Sweep.Split c i j k K η :=
    ⟨G.time,G.prior,G.early.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _)),G.strong,
      G.late.trans (mul_le_mul_of_nonneg_right H (norm_nonneg _)),G.lower,G.upper⟩
  refine ⟨i,j,J.trans_le (min_le_right _ _),k,L,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [x,mul_le_mul_of_nonneg_right g₁ P.le,mul_pos e P]
  · linarith only [x,mul_le_mul_of_nonneg_right g₂ P.le,mul_le_mul_of_nonneg_left Z d.le]
  · exact W.trans (mul_le_mul_of_nonneg_right (by linarith only [e,g₁]) (norm_nonneg _))
  · linarith only [dist_triangle (critical j c) (critical i c) (critical n c),E,
      mul_le_mul_of_nonneg_left X e.le,x,mul_le_mul_of_nonneg_right g₁ P.le,mul_pos e P]
  · linarith only [Z,U,mul_le_mul_of_nonneg_right H' (norm_nonneg (critical k c))]
  · linarith only [G'.late,mul_le_mul_of_nonneg_left X (zero_le_one.trans (h.trans H))]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨G',R.cap,R.lift⟩

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
