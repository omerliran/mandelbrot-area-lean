module

public import MandelbrotArea.RescaleCrowdCap
public import MandelbrotArea.RescaleLongWindow
public import MandelbrotArea.RimReturnGapTubeQuiet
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
# Self-covering families forced by center gains out to every fixed multiple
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

variable {P : ℂ → ℕ → ℝ → Prop}

public theorem Criterion.stable (Z : Criterion B P) (k : ℕ) (p : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B → ¬P c n L →
        proximity c n < (1+δ)*proximity c (n+k*(n+1)) := by
  induction k generalizing δ with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro c s _
    filter_upwards with n _ _
    rw [zero_mul,Nat.add_zero]
    linarith only [mul_pos p (proximity_pos s n)]
  | succ k ih =>
    obtain ⟨γ,g,y⟩ := small_step p
    obtain ⟨D,d,Y⟩ := ih g
    obtain ⟨L,C,l,t,F⟩ := Z.iterate k (by norm_num : (1:ℝ) ≤ 4)
    obtain ⟨A,a,H⟩ := cap_window g t
    obtain ⟨M,K,_,o,G⟩ := Z.iterate k a
    refine ⟨max D (max L M),d.trans (le_max_left _ _),?_⟩
    intro c s f
    have U : Tendsto (fun n : ℕ ↦ n+k*(n+1)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) tendsto_id
    filter_upwards [Y s f,U.eventually (H s f (one_pos.trans_le o))] with n j v
    intro h w
    have E : ¬P c n (max L M) := fun i ↦ w (Z.mono i (le_max_right _ _))
    have R := v (F s h (fun i ↦ E (Z.mono i (le_max_left _ _))))
      (G s h (fun i ↦ E (Z.mono i (le_max_right _ _)))) (Nat.le_add_right n _)
    rw [Nat.succ_mul,← Nat.add_assoc,show n+k*(n+1)+(n+1) = n+k*(n+1)+1+n by omega]
    apply (j h (fun i ↦ w (Z.mono i (le_max_left _ _)))).trans_le
    apply (mul_le_mul_of_nonneg_left R.le (by positivity : 0 ≤ 1+γ)).trans
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right y (proximity_pos s _).le

public theorem Criterion.multiples (Z : Criterion B P) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) → P c n L := by
  obtain ⟨γ,g,y⟩ := small_step p
  obtain ⟨L,t,F⟩ := Z.stable (k-1) g
  refine ⟨L,t,?_⟩
  intro c s f
  filter_upwards [F s.2 f,PhaseTube.quiet s f b g] with n h v
  intro e w
  by_contra u
  apply w.not_gt
  rw [show k*(n+1)-1 = n+(k-1)*(n+1) by rw [Nat.sub_mul,one_mul]; have := Nat.mul_le_mul_right (n+1) l;omega]
  exact combine s.2 g y (v e) (h e u)

public theorem stable (N k : ℕ) (b : 1 ≤ B) (p : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B → ¬Many c n N L →
        proximity c n < (1+δ)*proximity c (n+k*(n+1)) := by
  exact (criterion N b).stable k p

/-- Uniform geometry at the original return even if the gain only
occurs after many further returns. -/
public theorem multiples (N : ℕ) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) → Many c n N L := by
  exact (criterion N b).multiples l b p

public theorem coverage (s : c ∈ exceptional) (N : ℕ) (l : 0 < k) (b : 1 ≤ B) (p : 0 < δ)
    (h : ∀ L : ℝ, 1 ≤ L → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧ ¬Many c n N L) : Ample c := by
  by_contra f
  obtain ⟨L,t,F⟩ := multiples N l b p
  obtain ⟨_,⟨v,y,w⟩,z⟩ := ((h L t).and_eventually (F s f)).exists
  exact w (z v y)

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
