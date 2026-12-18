module

public import MandelbrotArea.SurgeryShortLiftStation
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
# A short test for isolating every marked root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

@[expose] public def Near (c : ℂ) (n i : ℕ) (C : ℝ) :=
  ∀ y ∈ zeros c n, dist (critical i c) (critical n c) ≤ C*(dist y c * ‖dyn c n‖)

public structure Test (c : ℂ) (n m : ℕ) (A C : ℝ) : Prop where
  cost : ∀ i < n, Near c n i C → ∀ j < m, ∃ y ∈ zeros c n,
    dist y c * ‖dyn c n‖ ≤ A*(‖critical j c‖^2*‖dyn c i‖)
  growth : ∀ i j, i < j → j < n → j < i+m →
    Near c n i C → Near c n j C → 2*‖dyn c i‖ ≤ ‖dyn c j‖

public theorem isolated (H : ℝ) (k : 1 ≤ K) (a : 0 < A) (q : ℕ) :
    ∃ C M : ℝ, 1 ≤ C ∧ 0 < M ∧ ∀ {c : ℂ} {n m : ℕ} {R r D : ℝ},
      c ∉ attracting → 0 < m → n ≤ q*m → Test c n m A C →
      0 < r → Punctures.Core c R r D H → Schottky.clear c R n →
      ¬ MarkedPair c n K M R r := by
  obtain ⟨B,η,l,e,v,g⟩ := Growth.contact_path H
  have p := one_pos.trans_le k
  have d : 0 < 1/(K*A) := by positivity
  obtain ⟨T,α,j',o,h⟩ := ShortLift.flow
    (by linarith only [l] : 1 ≤ B) e v d 1 q
  refine ⟨T*K,1/α,one_le_mul_of_one_le_of_one_le j' k,by positivity,?_⟩
  rintro c n m R r D s V N w y j f ⟨u,T₀,x,z,U,h₀,t,W,X,Y,_,Z,b,F⟩
  have i := (W x ⟨n,le_rfl,X⟩)
  have t' := h₀.trans_le i
  have L := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have E : ‖deriv ((quad c)^[n]) c‖ = ‖dyn c n‖ := by rw [(state _ _ _).2.deriv]; rfl
  have n' (i) (e : dist (critical i c) ((quad c)^[n] c) ≤ T * (dist x c * ‖dyn c n‖)) :
      Near c n i (T*K) := by
    intro z b
    rw [critical_eq n c, mul_assoc T K,← mul_assoc K]
    exact e.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Y.trans
        (mul_le_mul_of_nonneg_left (W z b) p.le)) L.le) (zero_le_one.trans j'))
  have P : Guard c ((quad c)^[n] c) n m (1/(K*A)*dist x c*‖dyn c n‖)
      (T*(dist x c*‖dyn c n‖)) := by
    refine ⟨?_,fun i j a b u w' y ↦ w.growth i j a b u (n' _ w') (n' _ y)⟩
    intro i l e j y
    obtain ⟨w',τ,ψ⟩ := w.cost i l (n' _ e) j y
    rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity)]
    have J := Y.trans (mul_le_mul_of_nonneg_left (W w' τ) p.le)
    linarith only [mul_le_mul_of_nonneg_right J L.le,mul_le_mul_of_nonneg_left ψ p.le]
  have e' := dist_pos.mp t'
  have S := h (x:=c) (m:=n) s L t' V N P E.ge (by rw [one_mul,E]) e' (g y j f U e')
  apply b
  apply S _ (mem_ball_self (mul_pos o t')) (Z.trans X.symm)
  rw [mem_ball]
  have J : 1/α * dist z x < dist x c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) t) dist_nonneg) (F.trans_le i)
  rwa [one_div,inv_mul_lt_iff₀ o] at J

end ShortLift

end
end MandelbrotArea.Periods.Surgery
