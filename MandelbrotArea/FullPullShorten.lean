module

public import MandelbrotArea.FullPullSame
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
# Cutting back at the exact radius of the critical value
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

variable {d e : ℝ}

@[expose] public def resize (d e : ℝ) (g : ℂ → ℂ) :=
  branch d g ∘ linear e

namespace Stop
variable (st : Stop c S n i d g)
include st

public theorem shorten (a : Contraction.First c R τ n S) (p : R ≤ d)
    (l : 0 < e) (m : e ≤ d) : Chart c e i (linear e) (resize d e g) := by
  have u := a.pos.trans_le p
  have k (z) (b : z ∈ disk) : linear e z ∈ ball 0 d :=
    ball_subset_ball m (maps l b)
  have t (z) (b : z ∈ disk) : (quad c)^[i] (resize d e g z) = linear e z :=
    st.solve u (k z b)
  have w := (initial c l).1
  refine ⟨w.target,w.base,w.bound,⟨?_,?_⟩,t⟩
  · exact fun z b ↦ (st.analytic u _ (k z b)).comp (w.target.ana _ b)
  intro x b y h z
  apply w.target.inj b h
  rw [← t _ b,← t _ h,z]

public theorem omits (a : Contraction.First c R τ n S) (p : R ≤ d)
    (l : 0 < e) (b : e ≤ ‖critical i c‖) : c ∉ resize d e g '' disk := by
  rintro ⟨v,m,k⟩
  have h := st.shorten a p l (b.trans (st.position a p).le)
  have y := mem_ball_zero_iff.mp (maps l m)
  rw [← h.critical_value m k] at y
  exact b.not_gt y

public lemma sample (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (p : R ≤ d) (q : R ≤ e) (l : i ≤ j) (b : 0 < B) :
    resize d B g (critical j c / (B:ℂ)) = (quad c)^[j-i] c := by
  rw [resize,comp_apply,linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.ne')]
  exact st.value w a p q l

end Stop

public lemma distance (c : ℂ) (i : ℕ) :
    dist ((quad c)^[i] c) c = size c i^2 := by
  rw [size,dist_eq_norm,← norm_pow,show ((quad c)^[i] 0)^2 = (quad c)^[i] c-c by
    have k := (zero_start c i).trans (critical_eq i c)
    rw [iterate_succ_apply',quad] at k
    exact eq_sub_of_add_eq k]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
