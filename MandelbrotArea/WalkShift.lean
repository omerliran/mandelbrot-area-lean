module

public import MandelbrotArea.ShiftEdge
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
# Carrying a chain and correcting its endpoint

The terminal vertex is prescribed independently of the motion of the
punctures. Its speed needs only one absolute bound at its own scale.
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

@[expose] public def Route (S : Set (ℂ → ℂ)) (b : ℂ) (m n : ℕ) (u : ℂ) :=
  Walk (Clear S b m) (unit m/16) 0 u n

namespace Hop
variable (h : Hop S b x m R)
include h

public lemma follow (d : Route S b m n w) (s : ∀ y, Shift S b x y (f y)) (e : f 0 = 0) :
    Route S x (m+1) (pieces m*n) (f w) := by
  unfold Route
  rw [← e]
  exact d.replace f (fun y a ↦ h.advance a (s y)) (fun y z a b' v ↦ h.subdivide a
    (s y) (h.edge_size a (s y) b' (s z) v) (fun _ k _ ↦ h.edge a (s y) b' (s z) v k))

public lemma adjust (d : Route S b m n w) (l : S.Finite) (k : 0 < K)
    (a : K ≤ scale m)
    (r : ∀ Z ∈ S, Z ≠ 0 → 1/K ≤ dist w (Z b))
    (j : ∀ Y ∈ S, dist w (Y b) ≤ dist w 0 → 200*K*dist (Y x) (Y b) ≤ 1)
    (v : 200*K*dist w u ≤ 1) (p : 1 ≤ K) :
    Route S x (m+1) (pieces m + pieces m*n) u := by
  obtain ⟨f,e,s⟩ := exists_shift h.src l x
  have q : 100*K*dist (f w) u ≤ 1 := by
    obtain ⟨Y,y,c,d⟩ := (s w).marked
    have b' := dist_triangle (f w) w u
    have m : dist (f w) w = dist (Y x) (Y b) := by
      rw [d,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
    rw [m] at b'
    linarith only [mul_le_mul_of_nonneg_left b' k.le,v,j Y y (c _ h.src.zero)]
  have b : 100*dist (f w) u ≤ 1/K := (le_div_iff₀ k).mpr (by linarith only [q])
  have m' := one_div_le_one_div_of_le one_pos p
  exact Walk.join (h.follow d s e) (h.subdivide d.last (s w)
    (by linarith only [b,m',p,a]) (fun Z y o ↦ by
      linarith only [r _ y o,b,unit_pos m,one_div_pos.mpr k]))

end Hop

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
