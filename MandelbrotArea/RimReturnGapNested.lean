module

public import MandelbrotArea.RimReturnGapLeap
public import MandelbrotArea.RescaleRatio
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
# Three ordered times with simultaneous derivative and root separation constraints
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

open Rescaling

public theorem nested_data (s : c ∈ exceptional) (e : ¬Ample c)
    (w : 0 < A) (p : 0 < ε) (B : ℝ) (m : ℕ) (κ : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ κ ≤ D ∧ ∀ᶠ n in atTop,
    ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Shielded c n B →
      ∃ w i j l, Two c w n D i j l ∧
        n/2 + m*(Rescaling.gap i j + 1) < i := by
  obtain ⟨T,_,H⟩ := final_visits p m
  let K := max 1 (T^2*B)
  have a : 1 ≤ K := le_max_left _ _
  have t : T^2*B ≤ 10^126*K^2 := by
    have l : T^2*B ≤ K := le_max_right _ _
    linarith only [l,a,le_self_pow₀ a (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨M,_,F⟩ := aligned p
  let V := 10^126*K^2
  have y : 144 ≤ V := by unfold V; linarith only [one_le_pow₀ a (n:=2)]
  obtain ⟨D,d,b,v,r,j⟩ := ((eventually_ge_atTop (100000:ℝ)).and
    ((eventually_ge_atTop κ).and
    ((eventually_ge_atTop (2*M+1)).and
    ((eventually_gt_atTop (threshold (Rescaling.travelCost ε) V)).and
    (eventually_ge_atTop (Rescaling.price (Rescaling.travelCost ε) V)))))).exists
  have u : D ≤ 2*D^2 := by nlinarith only [d]
  have l : 2*M+1 ≤ (2*D^2)^2 := v.trans (u.trans (by nlinarith only [u,d]))
  refine ⟨D,by linarith only [d],b,?_⟩
  filter_upwards [H s.2 e w,F s e w d l] with n h z
  intro J G Z
  obtain ⟨I,q,h₀⟩ := h J G
  obtain ⟨x,i,o,L,_,Y,W⟩ := z J G
  have Q : TwoMinima c n K i o L :=
    ⟨W.pos,W.index,W.step.prior,W.short,realized s y (r.trans_le u) Y W.step.toJump,
      W.cleared Y a (j.trans u)⟩
  exact ⟨x,i,o,L,W,time_ratio s.2 a Q (fence Z Q t).le q h₀⟩

/-- The two earlier isolated roots can be taken simultaneously.
The deeper one remains isolated even through the sum of their depths. -/
@[expose] public def Nested (c : ℂ) (n m : ℕ) (T : ℝ) :=
  ∃ l q : ℕ, 0 < l ∧ l < q ∧ n/2 + m*(q+1) < n ∧
    Leap c l T ∧ (‖dyn c (l+1)‖ ≤ T → (m+1)*(l+1) ≤ q) ∧
    ∃ x, (quad c)^[q] x = 0 ∧
      ∀ p ≤ q+l, ∀ y, (quad c)^[p] y = 0 → (p ≠ q ∨ y ≠ x) →
        T * dist x c < dist y c

public theorem nested (s : c ∈ exceptional) (e : ¬Ample c)
    (w : 0 < A) (p : 0 < ε) (B : ℝ) (m : ℕ) (y : 1 ≤ T) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Shielded c n B →
      Nested c n m T := by
  obtain ⟨D,d,j,h⟩ := nested_data s e w p B m (max T (4*(81*T)^(2^m)))
  have k := le_self_pow₀ d (by decide : (2:ℕ) ≠ 0)
  have F := ((le_max_right _ _).trans j).trans k
  have V : T ≤ D^2 := ((le_max_left _ _).trans j).trans k
  have P : T ≤ (2*D^2)^2 := by
    have W : 1 ≤ D^2 := d.trans k
    have E : 1 ≤ 2*D^2 := by linarith only [W]
    exact V.trans ((show D^2 ≤ 2*D^2 by linarith only [W]).trans
      (le_self_pow₀ E (by decide : (2:ℕ) ≠ 0)))
  filter_upwards [h] with n v
  intro a g z
  obtain ⟨u,i,b,l,Q,r⟩ := v a g z
  have N : NoShort c n := fun _ _ m ↦ s.2 (mem_iUnion.mpr ⟨_,m⟩)
  have J := Q.step.lt
  have K := Q.index
  obtain ⟨x,o,M⟩ := Q.step.isolated
  refine ⟨l,_,Q.pos,Q.short,r.trans (by omega),leap Q.tail V,fun t ↦ Q.ratio N y t F,
    x,o,?_⟩
  intro q t f U X
  exact (mul_le_mul_of_nonneg_right P dist_nonneg).trans_lt
    (M q (by unfold Rescaling.gap at t;omega) f U X)

end Gap

namespace Gap

public theorem nested_coverage (s : c ∈ exceptional)
    (w : 0 < A) (p : 0 < ε) (y : 1 ≤ T)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧
      Shielded c n B ∧ ¬ Nested c n m T) : Ample c := by
  by_contra e
  obtain ⟨_,⟨a,b,l,v⟩,u⟩ := (h.and_eventually (nested s e w p B m y)).exists
  exact v (u a b l)

public theorem guided_coverage (s : InfiniteReturns c)
    (p : 0 < ε) (y : 1 ≤ T) (a : 0 < η) (b : η < 1)
    (h : ∃ᶠ k in atTop, ε ≤ Contacts.gain c k ∧
      (∃ n L, Guided c n k L η) ∧ ¬ Nested c k m T) : Ample c := by
  have W := one_pos.trans_le (stretch_one a b)
  apply nested_coverage (B:=4*stretch (1-η)^2) (m:=m)
    s.exceptional_mem (show 0 < 4*stretch (1-η)^2 by positivity) p y
  exact h.mono (fun _ ⟨g,⟨_,_,G⟩,e⟩ ↦ ⟨G.upper,g,G.shielded,e⟩)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
