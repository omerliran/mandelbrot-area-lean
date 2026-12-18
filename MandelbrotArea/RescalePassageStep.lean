module

public import MandelbrotArea.RescalePassageTransport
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
# Carrying a marked terminal branch backward by one step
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public theorem step (k : 1 ≤ K) (M : ℝ) (e : 0 < ε) :
    ∃ C T δ : ℝ, K ≤ C ∧ M ≤ T ∧ 0 < δ ∧ δ ≤ ε ∧
      ∀ {a x : ℂ} {D : ℝ} {g : ℂ → ℂ} {n : ℕ},
        0 < D → Pull a (2*D) n g → clear a (2*D) (n+1) → dist a x ≤ D →
        Accessible x (g x) n K M ε → Accessible a (g a) n C T δ := by
  obtain ⟨T,δ,_,p,F⟩ := transport 2 M e
  refine ⟨max K (Punctures.cost 2 K),max M T,min δ ε,
    le_max_left _ _,le_max_left _ _,lt_min p e,min_le_right _ _,?_⟩
  intro a x D g n d h r j u
  have Q : Core a (2*D) D D 2 := ⟨d,by linarith only,by linarith only⟩
  have X : x ∈ closedBall a D := mem_closedBall.mpr (by rwa [dist_comm])
  have Y := mem_closedBall_self (x:=a) d.le
  refine ⟨h.ends _ (Q.inside Y),?_,?_⟩
  · rintro z ⟨i,l,w⟩
    obtain ⟨Z,t,rfl⟩ := Punctures.extend r (Q.inside Y) (l.trans (Nat.le_succ n)) w
    have N := u.near (Z x) ⟨i,l,t.ends _ (Q.inside X)⟩
    exact (compare_roots r Q le_rfl l h t X Y k N).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨S,w,v⟩ := u.logs
  exact ⟨_,adjust (F Q h r X Y w) (le_max_right _ _) (min_le_left _ _),
    cover h r (Q.inside X) (Q.inside Y) v⟩

public lemma weaken (u : Accessible a z n K M ε)
    (v : K ≤ C) (w : M ≤ T) (e : δ ≤ ε) : Accessible a z n C T δ := by
  obtain ⟨S,t,X⟩ := u.logs
  exact ⟨u.hit,fun _ j ↦ (u.near _ j).trans (mul_le_mul_of_nonneg_right v dist_nonneg),
    S,adjust t w e,X⟩

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
