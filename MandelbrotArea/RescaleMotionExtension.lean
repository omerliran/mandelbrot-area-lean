module

public import MandelbrotArea.RescaleMotionSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Topology.TietzeExtension

/-!
# Extending a small boundary motion with compact support
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Motion
variable {S D : Set ℂ}

public lemma coordinate (p : 0 < ε) (k : IsClosed S) {F : ℂ → ℝ}
    (u : ContinuousOn F S) (h : ∀ x ∈ S, |F x| ≤ ε) :
    ∃ v : ℂ → ℝ, Continuous v ∧ (∀ x, |v x| ≤ ε) ∧ EqOn v F S := by
  let G : C(S,ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp u⟩
  obtain ⟨g,b,d⟩ := G.exists_restrict_eq_forall_mem_of_closed
    (t:=Icc (-ε) ε) (fun x ↦ abs_le.mp (h x x.2))
    ⟨0,neg_nonpos.mpr p.le,p.le⟩ k
  exact ⟨g,g.continuous,fun x ↦ abs_le.mpr (b x),fun x hx ↦
    DFunLike.congr_fun d (⟨x,hx⟩ : S)⟩

public lemma extension (p : 0 < ε) (k : IsClosed S) (u : ContinuousOn f S)
    (h : ∀ x ∈ S, ‖f x - x‖ ≤ ε) :
    ∃ g : ℂ → ℂ, Continuous g ∧ (∀ x, ‖g x‖ ≤ 2*ε) ∧ ∀ x ∈ S, x + g x = f x := by
  have c := u.sub continuousOn_id
  obtain ⟨j,d,b,z⟩ := coordinate p k (Complex.continuous_re.comp_continuousOn c)
    fun x a ↦ (Complex.abs_re_le_norm _).trans (h x a)
  obtain ⟨l,e,w,t⟩ := coordinate p k (Complex.continuous_im.comp_continuousOn c)
    fun x a ↦ (Complex.abs_im_le_norm _).trans (h x a)
  refine ⟨fun x ↦ (j x:ℂ) + (l x:ℂ)*Complex.I, (Complex.continuous_ofReal.comp d).add
    ((Complex.continuous_ofReal.comp e).mul continuous_const),fun x ↦ ?_,fun x a ↦ ?_⟩
  · apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (b _) (w _)
  · simp only [z a,t a,Function.comp_apply, Complex.re_add_im, Pi.sub_apply, id_eq, add_sub_cancel]

public lemma supported (p : 0 < ε) (k : IsCompact S) (u : ContinuousOn f (frontier S))
    (h : ∀ x ∈ frontier S, ‖f x - x‖ ≤ ε) (y : ℂ) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn g f (frontier S) ∧ (∀ x, ‖g x - x‖ ≤ 2*ε) ∧
      ∃ B, ∀ x, B ≤ dist x y → x ∉ S ∧ g x = x := by
  obtain ⟨R,v⟩ := k.isBounded.subset_ball y
  obtain ⟨l,o,m,i,j⟩ := cutoff y zero_lt_one R
  obtain ⟨g,b,e,w⟩ := extension p isClosed_frontier u h
  refine ⟨fun x ↦ x + (l x:ℂ)*g x,continuous_id.add ((Complex.continuous_ofReal.comp o).mul b),
    fun x a ↦ ?_,fun x ↦ ?_,R+1,fun x a ↦ ?_⟩
  · have q : x ∈ S := k.isClosed.frontier_subset a
    dsimp only
    rw [i _ (mem_ball.mp (v q)).le,Complex.ofReal_one,one_mul,w x a]
  · dsimp only
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (m x)).trans (e x)
  · exact ⟨fun q ↦ by linarith [mem_ball.mp (v q)],by simp [j x a]⟩

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
