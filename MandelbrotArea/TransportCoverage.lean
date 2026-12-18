module

public import MandelbrotArea.TransportDepth
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage tests for separated critical values and arbitrary charts
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

open MeasureTheory

public theorem by_periods (p : 0 < L)
    (s : ∃ᶠ n in atTop, ∃ C : ↑components, period C = n+1 ∧ Periods.score a C ≤ L) :
    Ample a := by
  obtain ⟨q,inc,u⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp s)
  choose C k b using u
  have j : Injective C := fun _ _ e ↦
    inc.injective (Nat.succ.inj ((k _).symm.trans ((congrArg period e).trans (k _))))
  exact ample_of_scores C j p fun i ↦
    (b i).trans (le_mul_of_one_le_right p.le (by simp))

public theorem via_chains (h : InfiniteReturns a) (p : 0 < L)
    (s : ∃ᶠ n in atTop, ‖dyn a (n+1)‖ ≤ L ∧
      ∃ f R, Chain a n f ∧ ‖dyn a n‖*‖deriv f 0‖ = R ∧ PrefixTest a n R) : Ample a := by
  refine by_periods (L:=(48*L)^2) (by positivity) ?_
  apply s.mono
  rintro n ⟨m,f,R,g,b,t⟩
  obtain ⟨C,d,_,u⟩ := t.center (h.no_center n) g b
  exact ⟨C,d,u.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)⟩

public theorem isolated (h : InfiniteReturns a) (p : 0 < L)
    (s : ∃ᶠ n in atTop, ‖dyn a (n+1)‖ ≤ L ∧
      ∃ R, Isolated a n R ∧ PrefixTest a n R) : Ample a := by
  refine via_chains h p ?_
  apply s.mono
  rintro n ⟨m,R,g,t⟩
  obtain ⟨f,b,e,_⟩ := round_chart g
  exact ⟨m,f,R,b,by rw [e,mul_div_cancel₀ _ (norm_pos_iff.mpr g.nonzero).ne'],t⟩

@[expose] public def GoodReturn (a : ℂ) (n : ℕ) :=
  ∃ U V φ ψ, QuadraticLike ((quad a)^[n+1]) U V ∧ 0 ∈ filled ((quad a)^[n+1]) U ∧
    Charts a n U V φ ψ ∧ PrefixTest a n ‖deriv ψ 0‖

public lemma of_deep_return (h : DeepReturn a n) : GoodReturn a n := by
  obtain ⟨U,V,φ,ψ,q,p,g,l⟩ := h
  exact ⟨U,V,φ,ψ,q,p,g,of_deep l g.nonzero⟩

public theorem levels (s : ∃ᶠ n in atTop, GoodReturn a n) :
    InfiniteReturns a ∧ a ∈ exceptional ∧ Ample a := by
  have y : InfiniteReturns a := s.mono fun _ ⟨U,V,_,_,q,p,_⟩ ↦ ⟨U,V,q,p⟩
  refine ⟨y,y.exceptional_mem,via_chains y (by norm_num : (0:ℝ)<65) ?_⟩
  apply s.mono
  rintro n ⟨U,V,φ,ψ,q,p,g,l⟩
  refine ⟨Target.bounded g (subset_closure.trans q.inside) l.small p q.compact,
    tailChart a n U ψ,_,chain_of_charts g,?_,l⟩
  rw [← norm_mul,g.tail_deriv]

public theorem null :
    volume {a : ℂ | ∃ᶠ n : ℕ in atTop, GoodReturn a n} = 0 := by
  refine measure_mono_null ?_ ample_null
  intro a h
  exact ⟨(levels h).2.1.1,(levels h).2.2⟩

public theorem failure (e : ¬ Ample a) :
    ∀ᶠ n in atTop, ∀ U V φ ψ, QuadraticLike ((quad a)^[n+1]) U V →
    0 ∈ filled ((quad a)^[n+1]) U → Charts a n U V φ ψ →
    ‖deriv ψ 0‖*‖signedSum a n‖^2 ≤
      640*‖critical n a‖*cost a ‖signedSum a n‖ (n+1) := by
  have v := not_frequently.mp (fun h ↦ e (levels (a:=a) h).2.2)
  filter_upwards [v] with n x U V φ ψ q p g
  by_cases d : signedSum a n = 0
  · rw [d,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have l := lower_cost a n 0
    rw [mul_zero] at l
    positivity
  exact le_of_not_gt fun b ↦ x ⟨U,V,φ,ψ,q,p,g,d,b.le⟩

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
