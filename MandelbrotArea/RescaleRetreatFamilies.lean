module

public import MandelbrotArea.RescaleRetreatBoth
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

/-!
# Many returning branches together with a separated set of much earlier roots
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma relax {U : Set ℂ} (w : Crosses U y r d ε) (e : ε ≤ δ) :
    Crosses U y r d δ := by
  obtain ⟨x,h,l,m⟩ := w
  exact ⟨x,h,l.relax e,by linarith only [e,m]⟩

/-- A fixed common disk for every requested number of branches,
independent of how many terminal generations are discarded. -/
public theorem families (s : InfiniteReturns c) (f : ¬Ample c) (l : 0 < k)
    (b : 1 ≤ B) (p : 0 < δ) {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n)
    (a : ∀ n, P n → Shielded c n B ∧ (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∀ m : ℕ,
      ∃ᶠ n in atTop, P n ∧ Count c n (n-m) N B A ∧ ∃ F : Fin N → ℂ,
        Crowd.Disks c n N (σ*‖critical n c‖^2) ((2*A+2)*‖critical n c‖^2) F := by
  obtain ⟨A,t,G⟩ := simultaneous s f l b p h a
  refine ⟨A,t,?_⟩
  intro N
  obtain ⟨σ,ε,o,j,q,u,v,w,d⟩ := Crowd.choice N b (by linarith only [t] : 1 ≤ 2*A+2)
  refine ⟨σ,o,?_⟩
  intro m
  let τ := 1/(4*((N:ℝ)+1))
  have T : 0 < τ := by unfold τ;positivity
  apply (G m (min ε τ) (lt_min q T) ((min_le_left _ _).trans u)).mono
  rintro n ⟨g,y,E,F,H⟩
  have r : 0 ≤ ‖critical n c‖^2/B := by positivity
  have I : LinkedRoots c y n B ε := relax F (mul_le_mul_of_nonneg_right (min_le_left _ _) r)
  have J : Linked c y n (n-m) B τ := relax H (mul_le_mul_of_nonneg_right (min_le_right _ _) r)
  have Z := (a n g).1
  have U := s.exceptional_mem.2
  exact ⟨g,count U b ⟨y,E,J⟩,
    Crowd.select U b t le_rfl q o j v w d Z (Crowd.transfer U b Z q u I) E.le⟩

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
