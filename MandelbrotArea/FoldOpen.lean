module

public import MandelbrotArea.FoldFactor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Recenter the next pullback at the prescribed starting point while opening a critical value.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

namespace Chart
variable (s : Chart c (quad c z) n R m g)
include s

public lemma branched (h : c ∈ g '' disk) :
    ∃ f, Chart c z (n+1) R (m+1) f := by
  obtain ⟨v,i,b⟩ := h
  have p := mem_ball_zero_iff.mp i
  obtain ⟨a,d⟩ := Recurrence.turn s.ana s.inj i
  let k := fun x ↦ g (mobius v x) - c
  have l : AnalyticOnNhd ℂ k disk := a.fun_sub analyticOnNhd_const
  have e : InjOn k disk := fun _ hx _ hy t ↦ d hx hy (sub_left_inj.mp t)
  obtain ⟨φ,y,_,t⟩ := square_chart l e (by simp [k,b])
  have w₀ : z ∈ squarePre (k '' disk) :=
    ⟨v,i,by rw [show k v = _ - _ from rfl,mobius_self,s.base,quad,add_sub_cancel_right]⟩
  obtain ⟨w,j,q⟩ := y.bij.surjOn w₀
  have u : w^2 = v := by
    apply e (disk_square j) i
    rw [← t _ j,q,show k v = _ - _ from rfl,mobius_self,s.base,quad,add_sub_cancel_right]
  let f := φ ∘ mobius w
  obtain ⟨x,x'⟩ := Recurrence.turn y.analytic y.bij.injOn j
  have r (a) (k' : a ∈ disk) :
      (quad c)^[n+1] (f a) = (quad c)^[n] (g (factor v w a)) := by
    rw [iterate_succ_apply,show f a = φ _ from rfl,quad,t _ (mapsTo_mobius
       (mem_ball_zero_iff.mp j) k'),show k _ = _ - _ from rfl,sub_add_cancel,factor]
  obtain ⟨I,u₁,u₂⟩ := s.roots
  obtain ⟨J,d₁,d₂⟩ := pairs i j I u₁
  obtain ⟨a,h,z₁,z₂⟩ := s.nearby
  obtain ⟨b,o,b₁,b₂⟩ := lift_small i j u h
  refine ⟨f,x,x',by rw [show f 0 = φ _ from rfl,mobius_zero,q],
    fun _ m ↦ by rw [r _ m]; exact s.maps _ (Folds.maps i j m),
    ⟨J,d₁,fun _ m e ↦ d₂ _ m (u₂ _ (Folds.maps i j m) ((r _ m).symm.trans e))⟩,
    b,o,by rw [r _ o,b₁,z₁],?_⟩
  rw [pow_succ',pow_mul,iterate_succ_apply]
  exact (pow_le_pow_left₀ (sq_nonneg _) b₂ _).trans z₂

end Chart

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
