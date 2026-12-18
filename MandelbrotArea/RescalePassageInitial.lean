module

public import MandelbrotArea.RescalePassagePrincipal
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
# A terminal contact initializes logarithms with uniform comparisons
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

public lemma adjust (s : Coherent S M ε) (t : M ≤ A) (e : δ ≤ ε) : Coherent S A δ :=
  ⟨s.zero,fun _ h ↦ (s.bound _ h).trans t,
    fun _ h _ j v ↦ s.close _ h _ j (v.trans_le e)⟩

public lemma contact_logs (H : ℝ) :
    ∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧
      ∀ {c w : ℂ} {R r D : ℝ} {n : ℕ}, 0 < r → Core c R r D H →
        clear c R n → w ∈ marks c n R r →
        ∃ S, Coherent S M ε ∧ ChartLogs c w S {y | Earlier c n y} := by
  obtain ⟨q,s⟩ := capacity (H+1) Contacts.width_pos
  let N := radiusLog (2*H) q
  have A : 0 ≤ N := radiusLog_nonneg _ _
  have P := meshSize_pos A (2*H)
  refine ⟨max 1 N,min (Real.exp (-1)/4) (meshSize N (2*H)),le_max_left _ _,
    lt_min (by positivity) P,?_⟩
  rintro c w R r D n v b a ⟨g,z,rfl,x,y,j⟩
  have sub : ball c (r+D/2) ⊆ ball c R :=
    ball_subset_ball (by linarith only [b.room,b.pos])
  let m : Growth.Meeting := ⟨c,r+D/2,r,D/2,2*H,n,x,g,v,
    ⟨half_pos b.pos,by linarith,by linarith only [b.scale]⟩,
    fun _ k ↦ a _ (sub k),ball_subset_closedBall y,j,
    z.ana.mono sub,fun _ k ↦ z.ends _ (sub k)⟩
  have h : Hits m q := count_contacts s (half_pos b.pos) (r:=r+D/2)
    (by linarith only [b.room]) (by linarith only [b.scale]) a le_rfl z
  have W := complete_of_hits h
  by_cases o : Growth.Anchor m N
  · exact ⟨_,adjust (coherent_lifts o) (le_max_right _ _) (min_le_right _ _),chart W⟩
  have E (t) (p : Earlier c n t) : 2*dist (g c) c < dist t c := by
    obtain ⟨Y,F,k,d⟩ := W t p
    exact lt_of_not_ge fun U ↦ o ⟨_,_,k,by rw [d];exact U⟩
  obtain ⟨S,X,Z⟩ := direct (U:={t | Earlier c n t}) E
  exact ⟨S,adjust X (le_max_left _ _) (min_le_left _ _),Z⟩

public theorem initial :
    ∃ K M ε : ℝ, 1 ≤ K ∧ 1 ≤ M ∧ 0 < ε ∧
      ∀ {c a : ℂ} {D : ℝ} {n : ℕ} {g : ℂ → ℂ}, 0 < D → clear c (12*D) n →
        clear c (2*D) (n+1) → Pull c (12*D) n g → a ∈ ball c (4*D) → g a = a →
        Accessible c (g c) n K M ε := by
  obtain ⟨K,k,L⟩ := Contacts.locate 4
  obtain ⟨M,ε,m,e,F⟩ := contact_logs 8
  refine ⟨K,M,ε,k,m,e,?_⟩
  intro c a D n g d v w u j t
  have p : 0 < 4*D := by positivity
  have h : Core c (12*D) (4*D) D 8 := ⟨d,by linarith only [d],by linarith only⟩
  exact ⟨u.ends c (mem_ball_self (by positivity)),
    fun _ q ↦ L d (by linarith only [d]) (by linarith only) v w u (ball_subset_closedBall j) t q,
    F p h v ⟨g,u,rfl,a,j,t⟩⟩

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
