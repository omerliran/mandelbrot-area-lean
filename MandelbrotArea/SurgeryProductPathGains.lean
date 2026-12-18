module

public import MandelbrotArea.SurgeryProductPathPlateau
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
# An arbitrary short endpoint or an interval of shorter product obstructions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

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

public lemma near (v : 1 ≤ T) (k : 1 ≤ K) (h : ResidualProduct.Budget c n K d)
    (u : NearRecord c n m H ((T+2*T)*K)) : Record c m d H T := by
  intro i l e
  apply u _ l
  intro y j
  have b : T*d ≤ (T+2*T)*K*dist y c := by
    have r := mul_le_mul_of_nonneg_left (h _ j) (zero_le_one.trans v)
    linarith only [r,mul_nonneg (mul_nonneg (zero_le_one.trans v) (zero_le_one.trans k))
      (dist_nonneg (x:=y) (y:=c))]
  exact e.trans (by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _))

public theorem obstruction (p : 0 < δ) (a : H*Span.scaleCost ≤ A) (w : 2 ≤ H) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∀ m ≤ n, NearRecord c n m H C →
          ∀ L N : ℕ, N*(n-m) ≤ q*L → Failure c n n L A H C ∨
            ∃ z, m ≤ z ∧ Plateau c n z L N A H C := by
  obtain ⟨K,k,g⟩ := Rescaling.forced_marked p
  have y := one_pos.trans_le k
  have r := (mul_pos (by linarith only [w] : 0 < H) (one_pos.trans_le Span.scale_one)).trans_le a
  have σ : 0 < 1/(A*K) := by positivity
  obtain ⟨T,M,l,v,G⟩ := force (travelCost δ) k σ (q+2)
  refine ⟨(T+2*T)*K,one_le_mul_of_one_le_of_one_le (by linarith only [l]) k,?_⟩
  intro c B s u b
  filter_upwards [g s u b v] with n U
  intro x z m t D L N e
  obtain ⟨R,r,D₀,E,P,J,X⟩ := U x z
  obtain ⟨d,j,F,f⟩ := G s.2 P J E X
  have Y := ready s.2 k j F t w a (near l k F D) 0
  by_contra! h
  have V := traverse s.2 k j F a l w h.1 h.2 t e Y
  rw [Nat.zero_add] at V
  exact f V

end ProductPath

end
end MandelbrotArea.Periods.Surgery
