module

public import MandelbrotArea.BoundaryTrailChain
public import MandelbrotArea.BoundaryTrailFirstCompare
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
# Path comparison between adjacent last disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

public lemma FirstOut.unique (h : FirstOut m x Y d) (t : FirstOut m x Y e) : d = e :=
  le_antisymm (t.depth h.before) (h.depth t.before)

public lemma FirstOut.round (h : FirstOut m x Y d) (v : dyn x m ≠ 0)
    (a : Inner m x E V Y) : Round (terminal m x Y d) :=
  a.cut_round v (fun _ j p => h.before _ (by omega))

public lemma FirstOut.path (h : FirstOut m x Y d) (v : dyn x m ≠ 0)
    (a : Inner m x E V Y) (l : 2 ≤ d) :
    ∃ γ, γ ∈ trails 0 ((mark m 1).eval x) (terminal m x Y d) := by
  obtain ⟨s,t⟩ := h.ends v l
  obtain ⟨γ,k,_⟩ := (h.round v a).path s t
  exact ⟨γ,k⟩

public lemma FirstOut.skip (h : FirstOut m x Y d) (v : dyn x m ≠ 0)
    (e : Exits m n J x ψ) (s : Y ⊆ ψ '' disk)
    (l : n+J+2 ≤ d+d) (p : 2 ≤ j) (q : j ≤ n) :
    trails 0 ((mark m 1).eval x) (terminal m x Y d) ⊆
      ratioPaths ((mark m 1).eval x) ((mark m j).eval x) := by
  intro γ t
  refine ⟨t.1,t.2.1,?_⟩
  intro w eq
  exact h.miss v e s l p q (eq ▸ t.2.2 w)

/-- An endpoint-fixed homotopy in the larger of the two terminal
disks misses any of the specified later marks. -/
public theorem FirstOut.adjacent (h : FirstOut m x Y d) (t : FirstOut m x Y' e)
    (v : dyn x m ≠ 0) (a : Inner m x (ψ '' disk) V Y)
    (b : Inner m x (ψ '' disk) V Y') (s : Y' ⊆ Y)
    (w : (ψ '' disk) ∩ (normalized m x) ⁻¹' Y ⊆ Y')
    (z : Exits m n J x ψ) (r : 2 ≤ e) (l : n+J+2 ≤ e+e)
    (p : 2 ≤ j) (q : j ≤ n)
    (f : γ ∈ trails 0 ((mark m 1).eval x) (terminal m x Y d))
    (g : η ∈ trails 0 ((mark m 1).eval x) (terminal m x Y' e)) :
    JoinedIn (ratioPaths ((mark m 1).eval x) ((mark m j).eval x)) γ η := by
  have o : e ≤ d := h.depth fun i u => s (t.before i u)
  rcases h.compare t v a s w r with u|u
  · exact ((t.round v b).join (trails_mono u f) g).mono (t.skip v z b.sub l p q)
  exact ((h.round v a).join f (trails_mono u g)).mono (h.skip v z a.sub (by omega) p q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
