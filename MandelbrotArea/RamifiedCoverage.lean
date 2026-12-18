module

public import MandelbrotArea.RamifiedEstimate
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
# Coverage from ramified inverse branches over centers of unbounded periods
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

@[expose] public def Meets (c : ℂ) (H : ↑components) (A B : ℝ) : Prop :=
  let f := param (central H) (c-(central H).val)
  ∃ b < period H, ∃ g, Lift f g (period H+b) ∧ atStep f g b 0 = 0 ∧
    comparable c (g 1) (period H+b) B ∧ ‖mulAt c (g 1) (period H+b)‖ ≤ A

public lemma apart (r : c ∉ attracting) (H : ↑components) : c-(central H).val ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  apply r
  rw [← components_cover]
  exact mem_iUnion.mpr ⟨_,Dirichlet.center_in H⟩

public theorem meets_score (α : 0 < A) (β : 1 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c : ℂ} {H : ↑components},
      c ∉ attracting → Meets c H A B → score c H ≤ L := by
  obtain ⟨k,k',o⟩ := comparisons β
  refine ⟨cost k A ^ 2 + 1,by positivity,?_⟩
  intro c H r u
  obtain ⟨b,l,g,h,w,y,z⟩ := u
  have x := period_pos H
  have a := Nat.sub_add_cancel (by omega : 1 ≤ period H)
  have e : (central H).val+(c-(central H).val) = c := by abel
  have t := o h (by simpa only [param_one,e] using y)
  have v := (before H (Dirichlet.center_in H)).weaken (show b ≤ period H-1 by omega)
  have j := estimate (q := period H-1) (by rwa [a]) (central_hit H) v w
    (by rwa [e]) (apart r H) k' (by rwa [a]) α (by simpa only [a,slope,param_one,e] using z)
  unfold score jac
  rw [dist_eq_norm]
  exact (pow_le_pow_left₀ (by positivity) j 2).trans (le_add_of_nonneg_right zero_le_one)

public theorem coverage (r : c ∉ attracting) (α : 0 < A) (β : 1 ≤ B)
    (m : ∀ N : ℕ, ∃ H : ↑components, N ≤ period H ∧ Meets c H A B) : Ample c := by
  obtain ⟨L,l,w⟩ := meets_score α β
  have t : ∃ᶠ i in atTop, ∃ U : ↑components, period U = i ∧ Meets c U A B := by
    refine frequently_atTop.mpr fun i ↦ ?_
    obtain ⟨U,o,u⟩ := m i
    exact ⟨_,o,U,rfl,u⟩
  obtain ⟨q,j,o⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp t)
  choose U v s using o
  have u : Injective U :=
    fun i k e ↦ j.injective ((v i).symm.trans ((congrArg period e).trans (v k)))
  exact ample_of_scores U u l fun i ↦
    (w r (s i)).trans (le_mul_of_one_le_right l.le (by simp))

end
end MandelbrotArea.Periods.Ramified
