import Fair.Core

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : Values I G} {S : Finset G} {A : Alloc I G}

theorem Valid.permute (h : Valid S A) (p : Equiv.Perm I) : Valid S (A ∘ p) := by
  refine ⟨fun i => h.1 _, fun g hg => ?_⟩
  obtain ⟨i,hi,hu⟩ := h.2 g hg
  exact ⟨p.symm i, by simp [hi], fun j hj => p.injective (by simpa using hu (p j) hj)⟩

def Source (v : Values I G) (A : Alloc I G) (j : I) :=
  ∀ i, val v i (A j) ≤ u v A i

-- Each nontrivial orbit of p rotates strictly envied bundles.
def Rotation (v : Values I G) (A : Alloc I G) (p : Equiv.Perm I) :=
  (∃ i, p i ≠ i) ∧ ∀ i, p i ≠ i → u v A i < val v i (A (p i))

theorem cycle_of_no_source [Nonempty I] (hs : ¬ ∃ j, Source v A j) :
    ∃ p, Rotation v A p := by
  classical
  unfold Source at hs
  push Not at hs
  choose f hf using hs
  let C := univ.filter (fun s : Finset I => s.Nonempty ∧ s.image f ⊆ s)
  obtain ⟨s,hs,hm⟩ := exists_min_image C Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _, univ_nonempty, subset_univ _⟩⟩
  obtain ⟨hne,hsub⟩ := (mem_filter.mp hs).2
  have eq := eq_of_subset_of_card_le hsub
    (hm (s.image f) (mem_filter.mpr ⟨mem_univ _,hne.image _, image_mono f hsub⟩))
  let F := fun i => if i ∈ s then f i else i
  have sur : Function.Surjective F := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj,e⟩ := mem_image.mp (show i ∈ s.image f by rwa [eq])
      exact ⟨j,by simp [F,hj,e]⟩
    exact ⟨i,by simp [F,hi]⟩
  let q := Equiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have moved (i : I) (hi : i ∈ s) : q i ≠ i := by
    have h := hf i
    change F i ≠ i
    simp only [F,if_pos hi]
    intro e
    rw [e] at h
    exact lt_irrefl _ h
  obtain ⟨i,hi⟩ := hne
  refine ⟨q.symm, ⟨q i, by rw [q.symm_apply_apply]; exact (moved i hi).symm⟩, ?_⟩
  intro j hj
  have h : F (q.symm j) = j := q.apply_symm_apply _
  have e : f (q.symm j) = j := by
    unfold F at h
    split at h
    · exact h
    exact (hj h).elim
  simpa only [e] using hf (q.symm j)

inductive Eliminate (v : Values I G) : Finset G → Alloc I G → Prop
| start : Eliminate v ∅ (fun _ => ∅)
| add {S A j g} (prev : Eliminate v S A) (fresh : g ∉ S) (src : Source v A j) :
    Eliminate v (insert g S) (give A j g)
| rotate {S A p} (prev : Eliminate v S A) (step : Rotation v A p) :
    Eliminate v S (A ∘ p)

theorem Rotation.gain {p} (h : Rotation v A p) :
    welfare v A < welfare v (A ∘ p) := by
  obtain ⟨i,hi⟩ := h.1
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,h.2 i hi⟩
  by_cases e : p j = j
  · simp [u,e]
  exact (h.2 j e).le

theorem Eliminate.guarantee (h : Eliminate v S A) (hn : NN v) : Valid S A ∧ EF1 v A := by
  induction h with
  | start => exact ⟨valid_empty,fun _ _ => .inl le_rfl⟩
  | @add T B a g _ hg hs ih =>
    refine ⟨ih.1.give hg a,?_⟩
    intro i j
    have fresh := fun i => show g ∉ B i from fun h => hg (ih.1.1 i h)
    have inc : u v B i ≤ u v (give B a g) i := by
      by_cases e : i = a
      · simp [u,val,give,e,fresh,hn a g]
      simp [u,give,e]
    by_cases e : j = a
    · subst j
      refine .inr ⟨g, by simp [give],?_⟩
      have t := (hs i).trans inc
      simpa [val,give,fresh,add_comm] using add_le_add_left t (v i g)
    simp only [give,if_neg e] at *
    rcases ih.2 i j with b|⟨x,hx,b⟩
    · exact .inl (b.trans inc)
    exact .inr ⟨x,hx,b.trans (add_le_add_left inc _)⟩
  | @rotate T B p _ hp ih =>
    refine ⟨ih.1.permute p,?_⟩
    intro i j
    have inc : u v B i ≤ u v (B ∘ p) i := by
      by_cases e : p i = i
      · simp [u,e]
      exact (hp.2 i e).le
    rcases ih.2 i (p j) with b|⟨x,hx,b⟩
    · exact .inl (b.trans inc)
    exact .inr ⟨x,hx,b.trans (add_le_add_left inc _)⟩

theorem elimination_exists [Nonempty I] [Fintype G] (v : Values I G) (hn : NN v)
    (S : Finset G) : ∃ A, Eliminate v S A ∧ Valid S A ∧ EF1 v A := by
  classical
  suffices ∃ A, Eliminate v S A by
    obtain ⟨A,h⟩ := this
    exact ⟨A,h,h.guarantee hn⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨_,.start⟩
  | @insert g T hg ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨A,hA,hm⟩ := exists_max_image (univ.filter (Eliminate v T)) (welfare v)
      ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
    have h := (mem_filter.mp hA).2
    by_cases s : ∃ j, Source v A j
    · obtain ⟨j,hj⟩ := s
      exact ⟨_,.add h hg hj⟩
    obtain ⟨p,hp⟩ := cycle_of_no_source s
    exact (hp.gain.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,.rotate h hp⟩))).elim
end FD
