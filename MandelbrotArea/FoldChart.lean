module

public import MandelbrotArea.ContactCoverageTest
public import MandelbrotArea.DiskPairs
public import MandelbrotArea.SquaringChart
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
A univalent chart through a given point with a nearby zero and controlled multiplicity.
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

public structure Chart (c z : ℂ) (n : ℕ) (R : ℝ) (m : ℕ) (g : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ g disk
  inj : InjOn g disk
  base : g 0 = z
  maps : ∀ w ∈ disk, ‖(quad c)^[n] (g w)‖ < R
  roots : ∃ I : Finset ℂ, I.card ≤ 2^m ∧ ∀ w ∈ disk, (quad c)^[n] (g w) = 0 → w ∈ I
  nearby : ∃ w ∈ disk, (quad c)^[n] (g w) = 0 ∧
    ‖w‖^(2^m : ℕ) ≤ ‖(quad c)^[n] z‖/R

public lemma start (c : ℂ) (h : ‖z‖ < R) : ∃ g, Chart c z 0 R 0 g := by
  let v := z/(R:ℂ)
  have p := (norm_nonneg _).trans_lt h
  have d := Complex.ofReal_ne_zero.mpr p.ne'
  have e : ‖v‖ = ‖z‖/R := by rw [show v = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
  have r : ‖v‖ < 1 := e.trans_lt ((div_lt_one p).mpr h)
  let g := fun w ↦ (R:ℂ)*mobius v w
  have u : InjOn g disk := fun x a y b j ↦ injOn_mobius r a b (mul_left_cancel₀ d j)
  have k : g v = 0 := by rw [show g v = _ * _ from rfl,mobius_self,mul_zero]
  have m : v ∈ disk := mem_ball_zero_iff.mpr r
  refine ⟨g,fun w q ↦ analyticAt_const.mul
    (contDiffAt_mobius (n:=⊤) r (mem_ball_zero_iff.mp q)).analyticAt,u,?_,?_,
    ⟨{v},by simp,?_⟩,v,m,k,by simpa using e.le⟩
  · rw [show g 0 = _ * _ from rfl,mobius_zero]
    exact mul_div_cancel₀ _ d
  · intro w q
    rw [iterate_zero_apply,show g w = _ * _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (norm_mobius_lt_one r (mem_ball_zero_iff.mp q))
  exact fun w q h ↦ Finset.mem_singleton.mpr (u q m (h.trans k.symm))

namespace Chart
variable (s : Chart c (quad c z) n R m g)
include s

public lemma ordinary (d : c ∉ g '' disk) :
    ∃ f, Chart c z (n+1) R m f := by
  obtain ⟨f,a,y,e⟩ := ReturnJet.root_chart s.ana s.base
    (fun w k u ↦ d ⟨w,k,sub_eq_zero.mp u⟩)
  have t (w) (k : w ∈ disk) :
      (quad c)^[n+1] (f w) = (quad c)^[n] (g w) := by
    rw [iterate_succ_apply,e _ k]
  obtain ⟨I,i,j⟩ := s.roots
  obtain ⟨w,k,b,r⟩ := s.nearby
  refine ⟨f,a,fun _ p _ q h ↦ s.inj p q (by rw [← e _ p,← e _ q,h]),y,
    fun _ p ↦ by rw [t _ p]; exact s.maps _ p,
    ⟨I,i,fun _ p j' ↦ j _ p ((t _ p).symm.trans j')⟩,w,k,(t _ k).trans b,?_⟩
  rwa [iterate_succ_apply]

end Chart

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
