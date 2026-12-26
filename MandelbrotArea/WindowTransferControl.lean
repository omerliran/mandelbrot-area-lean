module

public import MandelbrotArea.WindowTransferCover
public import MandelbrotArea.WindowTransferChain
public import MandelbrotArea.WindowTransferDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# A uniform center estimate from finitely many windows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

namespace Run

/-- Uniform compact containment in any analytic disk coordinate
centered at a point of the last window. The depth and the resulting
fraction of the disk are independent of the return period. -/
public theorem depth (l : 0 < L) (d : 0 < δ) (k : ℕ) :
    ∃ (M : ℕ) (t : ℝ), k ≤ M ∧ 0 < t ∧ t < 1 ∧
      ∀ {m : ℕ} {c a : ℂ} {W : ℕ → Set ℂ} {f : ℂ → ℂ}, 0 < m →
        Run m c W L δ k M → a ∈ W M →
        AnalyticOnNhd ℂ f (closure (W k)) → MapsTo f (closure (W k)) disk →
        f a = 0 → ∀ x ∈ W M, ‖f x‖ ≤ t := by
  obtain ⟨M,b,e⟩ := collision l d k
  obtain ⟨t,u,v,H⟩ := finite_chain (2^M) ((pairs k M).card * 2^M)
  refine ⟨M,t,b,u,v,?_⟩
  intro m c a W f p r y h g z
  have s := r.good M b le_rfl
  have sub := (r.nested k M le_rfl b le_rfl).trans subset_closure
  refine H s.conn y (h.continuousOn.mono sub) z (g.mono sub Subset.rfl)
    (r.cover_size p f) (r.cover_maps g) ?_
  intro x w
  obtain ⟨n,i,q,t,j,k,o⟩ := e (fun j => (mark m j).eval x) (s.bounded x w)
  exact r.cover p d h g w q t j k o

/-- Two successive finite lists of times suffice. The later one finds
an exact period center. The earlier one bounds its distance to the
given parameter in units of the inverse center Jacobian. -/
public theorem control (l : 0 < L) (d : 0 < δ) (u : 0 < k) :
    ∃ (N : ℕ) (C : ℝ), k ≤ N ∧ 0 < C ∧
      ∀ {m : ℕ} {c : ℂ} {W : ℕ → Set ℂ}, 0 < m → Run m c W L δ k N →
        ∃ a ∈ W k, critical m a = 0 ∧ (∀ i < m, critical i a ≠ 0) ∧
          dist c a * ‖centerDerivative a m‖ ≤ C := by
  obtain ⟨M,t,j,o,v,P⟩ := depth l d k
  obtain ⟨N,b,Q⟩ := locate l d M
  refine ⟨N,4*L/(1-t)^2,j.trans b,div_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr v)),?_⟩
  intro m c W p r
  obtain ⟨a,i,e⟩ := Q (r.restrict j le_rfl)
  have y := r.nested k M le_rfl j b i
  have s := r.good k le_rfl (j.trans b)
  obtain ⟨V,φ,h,z,w,g⟩ := chart (mark_degree m) l s.conn y (fun x q => s.bounded x q 1 u)
  have map : MapsTo (invFunOn φ disk) (closure (W k)) disk :=
    h.bij.surjOn.mapsTo_invFunOn.mono w Subset.rfl
  have eq : invFunOn φ disk a = 0 := by
    rw [← z]
    exact h.bij.invOn_invFunOn.1 Charts.center_mem
  have bound := P p (r.restrict le_rfl b) i (h.inverse.mono w) map eq c (r.good M j b).mem
  have q := chart_estimate l o v h g (w (subset_closure s.mem)) bound
  rw [z] at q
  refine ⟨a,y,e,(s.marked a y).1,?_⟩
  rw [← mark_deriv e,norm_mul,Complex.norm_two]
  simp only [div_eq_mul_inv] at q ⊢
  linarith only [q]

end Run

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
