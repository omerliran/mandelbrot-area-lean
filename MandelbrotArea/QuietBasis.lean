module

public import MandelbrotArea.FewLabels
public import MandelbrotArea.SingleRoute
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The nearest moving mark avoiding the diagonal

The constant zero preimage is available at positive depth,
since an earlier center would be required for it to hit.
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

public theorem quiet_basis (s : clear b R n) (p : c ∈ ball b R) (k : 0 < n)
    (v : a ∈ ball b R) (h : Pull b R n g) (e : g a = a) :
    ∃ Y, Basis b R n g Y ∧ Frame (quiet b R n g Y) b R ∧
      ∀ Z ∈ quiet b R n g Y, Z ≠ 0 → 1 ≤ ‖Z c‖ := by
  let U : Set ℂ := {y | ∃ i ≤ n, ∃ f, Pull b R i f ∧ f c = y ∧ ∀ z ∈ ball b R, z ≠ f z}
  have u : U.Finite := by
    apply (zeros_finite c n).subset
    rintro _ ⟨i,l,f,t,rfl,_⟩
    exact ⟨i,l,t.ends _ p⟩
  have z : 0 ∈ U := ⟨0,Nat.zero_le _,fun _ ↦ 0,⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩,
    rfl,fun _ w ↦ s _ w 0 k⟩
  obtain ⟨y,m,o⟩ := u.toFinset.exists_min_image (fun y ↦ ‖y-g c‖) ⟨0,u.mem_toFinset.mpr z⟩
  obtain ⟨i,l,Y,t,rfl,d⟩ := u.mem_toFinset.mp m
  have j : Basis b R n g Y := ⟨s,h,⟨i,l,t⟩,fun _ w r ↦
    d _ v (e.symm.trans ((agreement s w l le_rfl t h r).2 v).symm)⟩
  refine ⟨Y,j,j.restricted d,?_⟩
  rintro Z ⟨⟨_,r,b',f,H,f'⟩,w⟩ n'
  have A : f c ∈ U := by
    refine ⟨r,b',f,H,rfl,?_⟩
    intro y k' m'
    apply w.resolve_left n' _ k'
    rw [f' k',coord,id_eq,coord,← m']
  have r := o _ (u.mem_toFinset.mpr A)
  rw [f' p,coord,norm_div,le_div_iff₀ (norm_pos_iff.mpr (j.sub p)),one_mul]
  exact r

public lemma Few.limited (s : Few b R n q) (h : Basis b R n g Y)
    (u : Z ∈ quiet b R n g Y) (v : Z ≠ 0) :
    Limited (fun t ↦ (Z t-coord g Y id t)/Z t) b R q := by
  have z (t) (p : t ∈ ball b R) : Z t ≠ 0 := h.frame.distinct u.1 h.zero v t p
  have o := h.frame.ana _ u.1
  obtain ⟨I,m,y⟩ := s.level
  refine ⟨fun t p ↦ ((o _ p).sub (h.chart analyticOnNhd_id _ p)).div (o _ p) (z _ p),
    fun _ p ↦ div_ne_zero (sub_ne_zero.mpr (u.2.resolve_left v _ p).symm) (z _ p),I,m,?_⟩
  intro t p l
  have r := (div_eq_one_iff_eq (z _ p)).mp l
  have w : t - g t = 0 :=
    (div_eq_zero_iff.mp (sub_eq_self.mp r)).resolve_right (h.sub p)
  apply y _ p
  rw [critical_eq]
  exact (congrArg ((quad t)^[n]) (sub_eq_zero.mp w)).trans (h.origin.ends t p)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
