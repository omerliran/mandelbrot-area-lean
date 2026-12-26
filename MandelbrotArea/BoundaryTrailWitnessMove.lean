module

public import MandelbrotArea.BoundaryTrailBasic
public import MandelbrotArea.BoundaryTrailWitness
import MandelbrotArea.BoundaryTrailAvoid
import MandelbrotArea.BoundaryTrailFirst
import MandelbrotArea.BoundaryTrailInner
import MandelbrotArea.BoundaryTrailMove
import MandelbrotArea.ReturnFrameClosed

/-!
# The first marked path under parameter motion

For each convergent ultrafilter choose a limiting frame, then a radius
with stable first failure. The corresponding terminal cut is a disk, so
one path in that disk suffices throughout the chosen ultrafilter.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

private lemma terminal_path (h : Weak b m n x ψ φ) (p : b.r < r) (q : r < 1)
    (l : 2 ≤ d) (t : FirstOut m x (ψ '' ball 0 r) d) :
    (trails 0 ((mark m 1).eval x) (terminal m x (ψ '' ball 0 r) d)).Nonempty := by
  have round : Round (terminal m x (ψ '' ball 0 r) d) :=
    (h.smaller p q).cut_round h.base.ne (fun j _ s ↦ t.before j (by omega))
  obtain ⟨i,j⟩ := t.ends h.base.ne l
  obtain ⟨γ,k,_⟩ := round.path i j
  exact ⟨γ,k⟩

/-- Any interior radius past the early marks supplies a first path. -/
public theorem starts_nonempty (l : 2 ≤ n) (h : ∃ ψ φ, Weak b m n x ψ φ)
    (v : Stops b m n J x) : (starts b m n x).Nonempty := by
  obtain ⟨ψ,φ,w⟩ := h
  obtain ⟨r,p,q⟩ := exists_between b.upper
  obtain ⟨d,t⟩ := first_out (v ψ φ w)
    (show ψ '' ball 0 r ⊆ ψ '' disk from image_mono (ball_subset_ball q.le))
  have j : n ≤ d := t.depth (fun i a ↦ image_mono (closedBall_subset_ball p) (w.early i a))
  obtain ⟨γ,k⟩ := terminal_path w p q (l.trans j) t
  exact ⟨γ,ψ,φ,w,r,p,q,d,j,t,k⟩

/-- A suitable witness persists after moving its endpoint to the nearby
first marked value. The witness can depend on the ultrafilter. -/
public theorem starts_persist (l : 2 ≤ n) (h : ∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ)
    (v : ∀ x ∈ S, Stops b m n J x) :
    Persists S (fun _ => 0) (mark m 1).eval (starts b m n) := by
  intro x hx u hs lim
  choose! P Q a using h
  have mem : ∀ᶠ y in (u : Filter ℂ), y ∈ S := hs
  have w := mem.mono fun y i ↦ a y i
  obtain ⟨ψ,φ,k,c,_⟩ := weak_limit u (X := id) (tendsto_id.mono_right lim) w
  have charts := w.mono fun _ i ↦ i.base.source
  obtain ⟨r,p,q,d,j,t,s⟩ := stable_failure u lim k (v x hx ψ φ k) charts c
  obtain ⟨γ,z⟩ := terminal_path k p q (l.trans j) t
  refine ⟨γ,⟨ψ,φ,k,r,p,q,d,j,t,z⟩,?_⟩
  have move := cut_move u lim k.base.ne k.base.source charts c q.le (j := d-2) z
  filter_upwards [w,s,move] with y i e g
  exact ⟨P y,Q y,i,r,p,q,d,j,e,g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
