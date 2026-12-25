module

public import MandelbrotArea.CaptureBranches
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Ray.Analytic.Log
import Ray.Koebe.Koebe

/-!
# Univalent inverse of a quadratic-like return up to first exit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Capture
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z w : ℂ} {q n i m k : ℕ} {r R δ : ℝ}
  {U V A X : Set ℂ} {f g : ℂ → ℂ}

/-- The inverse chosen at x stays in the given source. Avoiding the
little filled set is preserved on the entire disk, including its center. -/
public lemma lift_return (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (b : x ∈ U)
    (a : AnalyticOnNhd ℂ g disk) (d : g 0 = (quad c)^[q] x)
    (v : MapsTo g disk (V \ filled ((quad c)^[q]) U)) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h disk ∧ h 0 = x ∧
      (∀ w ∈ disk, (quad c)^[q] (h w) = g w) ∧
      MapsTo h disk (V \ filled ((quad c)^[q]) U) := by
  obtain ⟨φ,ψ,P,Q,o,T⟩ := s.degree_two
  obtain ⟨u,l,rfl⟩ := P.bij.surjOn b
  let G := fun w ↦ invFunOn ψ disk (g w)
  have an : AnalyticOnNhd ℂ G disk := fun w e ↦ (Q.inverse _ (v e).1).comp (a _ e)
  have gt (w : ℂ) (e : w ∈ disk) : ψ (G w) = g w :=
    Q.bij.invOn_invFunOn.2 (v e).1
  have sq (w : ℂ) (e : w ∈ disk) : G w ∈ disk :=
    (invFunOn_pos (Q.bij.surjOn (v e).1)).1
  have gl : G 0 = quad 0 u := by
    unfold G
    rw [d,T _ l,quad,add_zero]
    exact Q.bij.invOn_invFunOn.1 (by
      rw [disk,mem_ball_zero_iff,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp l) (by decide))
  have nz (w) (e : w ∈ disk) : G w - 0 ≠ 0 := by
    intro h
    have Z := T 0 Charts.center_mem
    rw [o,zero_pow (by decide : 2 ≠ 0)] at Z
    apply (v e).2
    rw [← gt w e,sub_eq_zero.mp h,← Z]
    exact Level.advance z
  obtain ⟨r,A,D,E⟩ := ReturnJet.root_chart an gl nz
  have m (w) (e : w ∈ disk) : r w ∈ disk := by
    have L := sq w e
    rw [disk,mem_ball_zero_iff,← E w e,quad,add_zero,norm_pow] at L
    exact mem_ball_zero_iff.mpr (by nlinarith only [L,sq_nonneg (‖r w‖-1)])
  have t (w) (e : w ∈ disk) : (quad c)^[q] (φ (r w)) = g w := by
    have j := E w e
    rw [quad,add_zero] at j
    rw [T _ (m w e),j,gt w e]
  refine ⟨φ ∘ r,fun w e ↦ (P.analytic _ (m _ e)).comp (A _ e),by simp [D],t,?_⟩
  intro w e
  refine ⟨s.inside (subset_closure (P.bij.mapsTo (m w e))),fun h ↦ (v e).2 ?_⟩
  rw [← t w e]
  exact Level.advance h

/-- A single target radius suffices for every orbit outside K. We
start the inverse at the last point in U before its first exit. -/
public theorem central (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∉ filled ((quad c)^[q]) U,
      Room c x r (filled ((quad c)^[q]) U) := by
  let K := filled ((quad c)^[q]) U
  let D := closure U \ (quad c)^[q] ⁻¹' U
  have dc : IsCompact D := s.relatively_compact.diff
    (s.open_source.preimage (entire _ _).continuous)
  have dt : D ⊆ V \ K := fun _ a ↦ ⟨s.inside a.1,fun b ↦ a.2 (b 1)⟩
  obtain ⟨R,p,u⟩ := dc.exists_thickening_subset_open
    (s.open_target.sdiff s.compact.isClosed) dt
  obtain ⟨δ,h,j⟩ := s.compact.exists_thickening_subset_open s.open_source
    (fun _ b ↦ b 0)
  let r := min 1 (min R δ)
  have P : 0 < r := lt_min one_pos (lt_min p h)
  have e (k : ℕ) (x : ℂ) (b : x ∈ U) (l : ((quad c)^[q])^[k] x ∉ U) :
      ∃ (n : ℕ) (g : ℂ → ℂ), Pullback c ((quad c)^[n] x) n r g ∧ g 0 = x ∧
        MapsTo g disk (V \ K) := by
    induction k generalizing x with
    | zero => exact (l b).elim
    | succ k ih =>
      by_cases t : (quad c)^[q] x ∈ U
      · rw [iterate_succ_apply] at l
        obtain ⟨n,g,L,B,M⟩ := ih _ t l
        obtain ⟨f,A,C,F,W⟩ := lift_return s z b L.ana B M
        exact ⟨n+q,f,⟨P,A,fun w v ↦ by
          rw [iterate_add_apply,F w v,L.solves _ v,iterate_add_apply]⟩,C,W⟩
      refine ⟨0,fun w ↦ x+(r:ℂ)*w,⟨P,fun _ _ ↦ analyticAt_const.add
        (analyticAt_const.mul analyticAt_id),fun _ _ ↦ rfl⟩,by simp,?_⟩
      intro w v
      exact u (mem_thickening_iff.mpr ⟨x,⟨subset_closure b,t⟩,
        (mem_ball.mp (disk_affine (x:=x) P v)).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))⟩)
  refine ⟨r,P,min_le_left _ _,fun x a ↦ ?_⟩
  by_cases L : x ∈ U
  · obtain ⟨k,l⟩ := not_forall.mp a
    obtain ⟨n,g,W,d,o⟩ := e k x L l
    exact ⟨n,g,W,d,fun _ v ↦ (o v).2⟩
  apply room_zero c P
  intro w m t
  apply L
  exact j (mem_thickening_iff.mpr ⟨w,t,by
    rw [dist_comm]
    exact (mem_ball.mp m).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)

/-- A shifted copy cannot contain the critical point during a
nonzero proper part of the return. -/
public lemma shift_free (s : QuadraticLike ((quad c)^[q]) U V)
    (p : 0 < i) (l : i < q) : (0:ℂ) ∉ tile c q U i := by
  intro a
  have b : (0:ℂ) ∈ (quad c)^[i] '' U := image_mono (show
    filled ((quad c)^[q]) U ⊆ U from fun _ e ↦ e 0) a
  have o := iterate_open c i U s.open_source
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds b)
  let u := (δ/2:ℝ)
  have e : (u:ℂ) ∈ ball (0:ℂ) δ := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (by unfold u; positivity)]
    exact half_lt_self d
  have f : -(u:ℂ) ∈ ball (0:ℂ) δ := by rwa [mem_ball_zero_iff,norm_neg,← mem_ball_zero_iff]
  have eq := tail_inj s p l.le (k e) (k f)
    (equal_after (Nat.sub_pos_of_lt l) (by simp [quad]))
  exact (Complex.ofReal_ne_zero.mpr (half_pos d).ne') (neg_eq_self.mp eq.symm)

/-- Points of the global filled set whose forward orbit never enters
the little filled set. -/
@[expose] public def outside (c : ℂ) (q : ℕ) (U : Set ℂ) :=
  {x | Tip.bounded c x ∧ ∀ i, (quad c)^[i] x ∉ filled ((quad c)^[q]) U}

public lemma forward (n : ℕ) :
    MapsTo ((quad c)^[n]) (outside c q U) (outside c q U) := by
  intro x e
  exact ⟨e.1.advance n,fun i h ↦ e.2 (i+n) (by rwa [iterate_add_apply])⟩

public lemma before (s : QuadraticLike ((quad c)^[q]) U V)
    (h : c ∈ M) (p : 0 < i) (l : i < q) (P : 0 < r) (a : r ≤ 1)
    (L : ∀ x ∈ outside c q U, Room c x r (tile c q U (i+1))) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ x ∈ outside c q U, Room c x R (tile c q U i) := by
  have k : IsCompact (tile c q U i) := s.compact.image (entire _ _).continuous
  obtain ⟨ε,b,m⟩ := Metric.mem_nhds_iff.mp (k.isClosed.isOpen_compl.mem_nhds
    (mem_compl (shift_free s p l)))
  let δ := min 1 (ε/2)
  have D : 0 < δ := lt_min one_pos (half_pos b)
  have u : δ ≤ 1 := min_le_left _ _
  have d := sq_pos_of_pos D
  have w : δ^2 ≤ δ := by nlinarith
  have B : 0 < δ^2/12 := by positivity
  have T : r*(δ^2/12) ≤ δ :=
    (mul_le_of_le_one_left B.le a).trans (by linarith)
  refine ⟨_,mul_pos P B,T.trans u,fun x e ↦ ?_⟩
  rcases lt_or_ge ‖x‖ δ with j|j
  · apply room_zero c (mul_pos P B)
    intro z v
    apply m
    rw [mem_ball,dist_zero_right]
    have t := dist_triangle z x 0
    rw [dist_zero_right,dist_zero_right] at t
    linarith [mem_ball.mp v,show δ ≤ ε/2 from min_le_right _ _]
  have E : quad c x ∈ outside c q U := forward 1 e
  obtain ⟨n,g,v,f,G⟩ := L _ E
  have J : δ^2/12 ≤ 1 := by linarith
  have W := shrink v B J
  have w0 := W.ana
  obtain ⟨F,A,O,I⟩ := ReturnJet.root_chart w0 (z:=x) (a:=c) (by simp [f]) (by
    intro y yD N
    have N' := shrink_into h E.1 a v f d (w.trans u) yD
    rw [sub_eq_zero.mp N,mem_ball,dist_comm,dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at N'
    exact N'.not_ge (pow_le_pow_left₀ D.le j 2))
  refine ⟨n+1,F,⟨W.pos,A,fun z hz ↦ by
    rw [iterate_succ_apply,I _ hz,iterate_succ_apply]; exact W.solves _ hz⟩,O,?_⟩
  intro z hz t
  apply G _ (homothety B J hz)
  have M := tile_add t 1
  rw [Nat.add_comm] at M
  rw [← I z hz]
  exact M

/-- Avoiding a different phase first does not cost an uncontrolled
amount, since there are only finitely many phases for a fixed return. -/
public theorem individual (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (p : 0 < q) (h : c ∈ M) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i, ∀ x ∈ outside c q U, Room c x r (tile c q U i) := by
  obtain ⟨R,P,a,t⟩ := central s z
  have e (x : ℂ) (b : x ∈ outside c q U) : Room c x R (tile c q U 0) := by
    rw [tile_zero]
    exact t x (b.2 0)
  have W (i : ℕ) (l : i ≤ q) :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ outside c q U, Room c x r (tile c q U i) := by
    induction l using Nat.decreasingInduction with
    | self =>
      refine ⟨R,P,a,fun x b ↦ ?_⟩
      obtain ⟨n,g,L,F,H⟩ := t x (b.2 0)
      refine ⟨n,g,L,F,fun w v d ↦ H _ v ?_⟩
      simpa using wrap d le_rfl
    | of_succ i l ih =>
      rcases i.eq_zero_or_pos with E|E
      · subst i
        exact ⟨R,P,a,e⟩
      obtain ⟨r,H,u,j⟩ := ih
      exact before s h E l H u j
  choose r v b T using fun i : Fin q ↦ W i.val i.isLt.le
  obtain ⟨i,_,L⟩ := Finset.exists_min_image Finset.univ r
    ⟨⟨0,p⟩,Finset.mem_univ _⟩
  refine ⟨r i,v i,b i,fun j x B ↦ ?_⟩
  let k : Fin q := ⟨j%q,Nat.mod_lt j p⟩
  obtain ⟨n,g,S,F,A⟩ := (T k x B).mono (v i) (L k (Finset.mem_univ _))
  exact ⟨n,g,S,F,fun w m d ↦ A w m (tile_mod d)⟩

public lemma parameter (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (p : 0 < q) : c ∈ M := by
  obtain ⟨B,b⟩ := orbit_bound (c:=c) p s.relatively_compact
  exact ⟨B,b 0 (fun i ↦ subset_closure (z i))⟩

/-- Uniform conical times, with a radius depending on the given
restriction. No condition on intersections of the filled sets. -/
public theorem disks (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (p : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ x ∈ outside c q U, ∀ N : ℕ,
      ∃ (n : ℕ) (g : ℂ → ℂ), N ≤ n ∧ Pullback c ((quad c)^[n] x) n R g ∧ g 0 = x := by
  have h := parameter s z p
  obtain ⟨r,P,a,t⟩ := individual s z p h
  obtain ⟨R,J,b,G⟩ := simultaneous h P a (X:=outside c q U)
    (fun _ t ↦ t.1) (fun n ↦ forward n) (tile c q U)
    (fun n _ _ d ↦ tile_add d n) t q
  refine ⟨R,J,b,fun x u N ↦ ?_⟩
  obtain ⟨m,g,l,D,F⟩ := G 0 _ (forward N u)
  have avoid (i : ℕ) (_ : i < N) : critical i c ∉ g '' disk := by
    rintro ⟨w,e,W⟩
    apply F w e
    refine mem_iUnion₂.mpr ⟨(i+1)%q,Nat.mod_lt _ p,?_⟩
    rw [Nat.zero_add,W]
    exact tile_mod (show critical i c ∈ tile c q U (i+1) from ⟨0,z,zero_start _ _⟩)
  obtain ⟨f,A,O,T⟩ := ReturnJet.regular_lift l.ana avoid le_rfl D.symm
  refine ⟨m+N,f,Nat.le_add_left _ _,⟨J,A,?_⟩,O⟩
  intro w e
  rw [iterate_add_apply,T w e,l.solves w e,iterate_add_apply]

end
end MandelbrotArea.Periods.Renorm.Capture
