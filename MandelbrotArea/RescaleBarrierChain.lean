module

public import MandelbrotArea.RescaleBarrierMove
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
# Connecting two arbitrary points through a return comparison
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

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

public theorem carry {M : ℝ} {P : ℂ → ℕ → ℕ → ℝ → Prop}
    (e : ∀ {a i n A B}, P a i n A → A ≤ B → P a i n B)
    (_l : 1 ≤ L) (b : 1 ≤ B)
    (w : ∀ B : ℝ, 1 ≤ B →
      ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ}, c ∉ attracting → 0 < D →
        dist c a ≤ L*D → clear a (M*D) (n+1) → i ≤ n → P a i n B →
        dist a x ≤ D → P x i n C) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      (∀ y ∈ S, clear y (M*D) (n+1)) → i ≤ n → a ∈ S → x ∈ S →
      P a i n B → P x i n C := by
  obtain ⟨m,g⟩ := Circuit.reach (2*L)
  have H (j : ℕ) :
      ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ},
        c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) →
        (∀ y ∈ S, clear y (M*D) (n+1)) → i ≤ n → Circuit.linked S D a j x →
        P a i n B → P x i n C := by
    induction j with
    | zero =>
      refine ⟨B,le_rfl,?_⟩
      intro c a x n i D S _ _ _ _ _ h u
      exact (show x = a from h).symm ▸ u
    | succ j ih =>
      obtain ⟨U,d,E⟩ := ih
      obtain ⟨V,r,F⟩ := w U (b.trans d)
      refine ⟨V,d.trans r,?_⟩
      intro c a x n i D S s p v t k h u
      rcases h with h|⟨y,o,z,h⟩
      · exact e (E s p v t k h u) r
      exact F s p (by rw [dist_comm];exact mem_closedBall.mp (v o)) (t _ o) k (E s p v t k h u) z
  obtain ⟨C,d,F⟩ := H m
  refine ⟨C,d,?_⟩
  intro c a x n i D S s p v t u k r j h
  apply F s p v u k (g t r j p _) h
  intro y o
  rw [mem_closedBall]
  linarith only [mem_closedBall.mp (v o),mem_closedBall.mp (v r),dist_triangle y c a,dist_comm c a]

public theorem reach (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      (∀ y ∈ S, clear y (3*D) (n+1)) → i ≤ n → a ∈ S → x ∈ S →
      AtScale a i n B → AtScale x i n C :=
  carry (M:=3) (fun h w ↦ increase h w) l b (fun _ u ↦ move l u)

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
