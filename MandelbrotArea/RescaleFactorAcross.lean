module

public import MandelbrotArea.RescaleFactorBand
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
# Comparison with all precritical points along the thickened set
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

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

@[expose] public def Close (Y : ℂ → ℂ) (a : ℂ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ z ∈ zeros a n, dist (Y a) a ≤ B*dist z a

public lemma step (d : 0 < D) (b : 1 ≤ B) (v : clear a (4*D) (n+1))
    (e : Continuous Y) (h : ∀ x ∈ closedBall a D, (quad x)^[i] (Y x) = 0)
    (t : i ≤ n) (q : Close Y a n B) (u : dist a x ≤ D) :
    Close Y x n (Punctures.cost 2 B) := by
  have R : Core a (4*D) D D 2 := ⟨d,by linarith only [d],by linarith only [d]⟩
  obtain ⟨Z,g,o⟩ := local_pull d (by linarith only [d] : D < 4*D)
    (fun x j m k ↦ v _ j m (k.trans_le (t.trans (Nat.le_succ _)))) e h
  have A := mem_closedBall_self (x:=a) d.le
  have M : x ∈ closedBall a D := mem_closedBall.mpr (by rwa [dist_comm])
  rintro z ⟨j,l,y⟩
  obtain ⟨W,k,rfl⟩ := Punctures.extend v (R.inside M) (l.trans (Nat.le_succ _)) y
  rw [o M]
  apply compare_roots v R t l g k A M b
  rw [← o A]
  exact q _ ⟨j,l,k.ends _ (R.inside A)⟩

public theorem across (L : ℝ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ} {Y : ℂ → ℂ},
      0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S → c ∈ S →
      (∀ y ∈ S, clear y (4*D) (n+1)) → i ≤ n → Continuous Y →
      (∀ x ∈ band S D, (quad x)^[i] (Y x) = 0) →
      Close Y c n B → ∀ x ∈ band S D, Close Y x n C := by
  obtain ⟨m,f⟩ := Circuit.reach L
  have G (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ {c x : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ} {Y : ℂ → ℂ},
      0 < D → (∀ y ∈ S, clear y (4*D) (n+1)) → i ≤ n → Continuous Y →
      (∀ x ∈ band S D, (quad x)^[i] (Y x) = 0) →
      Close Y c n B → Circuit.linked S D c j x → Close Y x n C := by
    induction j with
    | zero =>
      refine ⟨B,b,?_⟩
      intro c x n i D S Y _ _ _ _ _ h j
      exact (show x = c from j).symm ▸ h
    | succ j ih =>
      obtain ⟨U,o,g⟩ := ih
      refine ⟨max U (Punctures.cost 2 U),o.trans (le_max_left _ _),?_⟩
      intro c x n i D S Y d v t e h q r
      rcases r with r|⟨y,a,m,r⟩
      · exact fun z w ↦ (g d v t e h q r z w).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) dist_nonneg)
      have k := step d o (v _ a) e (fun x u ↦ h _ (band_ball a u)) t (g d v t e h q r) m
      exact fun z w ↦ (k z w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨C,u,J⟩ := G (m+1)
  refine ⟨C,u,?_⟩
  rintro c n i D S Y d v g a w t e h q x ⟨y,o,r⟩
  exact J d w t e h q (Or.inr ⟨y,o,by rwa [dist_comm],f g a o d v⟩)

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
