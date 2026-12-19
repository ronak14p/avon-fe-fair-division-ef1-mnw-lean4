import Fair.Core

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {G : Type} [DecidableEq G]
variable {v : Values (Fin n) G}

-- The rank-zero player moves to the end. Ties are unrestricted.
def nextRank (hold : Bool) (k : ℕ) (r : Fin n) :=
  if hold ∧ k = 2 then r else r - 1

inductive Picks (hold : Bool) (v : Values (Fin n) G) :
    Finset G → (Fin n → Fin n) → Alloc (Fin n) G → Prop
| nil (r) : Picks hold v ∅ r (fun _ => ∅)
| pick {S r A i g} (first : r i = 0) (hg : g ∈ S)
    (best : ∀ x ∈ S, v i x ≤ v i g)
    (tail : Picks hold v (S.erase g) (fun j => nextRank hold S.card (r j)) A) :
    Picks hold v S r (give A i g)

abbrev Draft (v : Values (Fin n) G) := Picks false v

theorem turn_last {x : Fin n} (hx : x ≠ 0) : x - 1 < (0 : Fin n) - 1 := by
  have h : (0 : Fin n) - 1 = ⟨n-1, by have := NeZero.pos n; omega⟩ := by
    apply sub_eq_iff_eq_add.mpr
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k =>
      change 0 = Fin.last k + 1
      simp
  rw [h, Fin.lt_def, Fin.val_sub_one_of_ne_zero hx]
  simp only
  omega

theorem Draft.guarantee {S r A} (d : Draft v S r A) (hn : NN v)
    (hr : Function.Injective r) :
    Valid S A ∧ EF1 v A ∧ ∀ i j, r i < r j → val v i (A j) ≤ u v A i := by
  induction d with
  | nil => exact ⟨valid_empty, fun _ _ => .inl le_rfl, fun _ _ _ => le_rfl⟩
  | @pick S r A a g ha hg hm _ ih =>
    simp only [nextRank,Bool.false_eq_true,false_and,if_false] at ih
    obtain ⟨hv,hf,he⟩ := ih (fun _ _ h => hr (sub_left_inj.mp h))
    have fresh : g ∉ A a := fun h => notMem_erase g S (hv.1 a h)
    have lead (j : Fin n) (hj : j ≠ a) : val v a (A j) ≤ v a g + u v A a := by
      rcases hf a j with h|⟨x,hx,h⟩
      · exact h.trans (le_add_of_nonneg_left (hn a g))
      linarith [hm x (mem_erase.mp (hv.1 j hx)).2]
    refine ⟨by simpa [hg] using hv.give (notMem_erase g S) a, ?_, ?_⟩
    · intro i j
      by_cases e : i = j
      · subst j; exact .inl le_rfl
      by_cases ia : i = a
      · subst i
        left
        simpa [u,give,Ne.symm e,val,fresh] using lead j (Ne.symm e)
      by_cases ja : j = a
      · subst j
        have hi := he i a (by rw [ha]; exact turn_last (fun h => ia (hr (h.trans ha.symm))))
        exact .inr ⟨g, by simp [give], by
          simp [u,give,ia,val,fresh]
          unfold u val at hi
          linarith⟩
      simpa [give,u,ia,ja] using hf i j
    · intro i j hij
      have ja : j ≠ a := by
        rintro rfl
        rw [ha] at hij
        exact (Fin.not_lt_zero _ hij)
      by_cases ia : i = a
      · subst i
        simpa [u,give,ja,val,fresh] using lead j ja
      have hi : r i ≠ 0 := fun h => ia (hr (h.trans ha.symm))
      have hj : r j ≠ 0 := fun h => ja (hr (h.trans ha.symm))
      have h := he i j (by
        rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hi, Fin.val_sub_one_of_ne_zero hj]
        have : 0 < (r i).val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
        omega)
      simpa [u,give,ia,ja] using h

-- The reference set contains the k lowest-valued goods, with arbitrary ties.
def Bottom (w : G → ℝ) (R : Finset G) :=
  ∀ x ∈ R, ∀ y ∉ R, w x ≤ w y

theorem Bottom.compare {w : G → ℝ} {R S : Finset G} (h : Bottom w R)
    (hc : S.card = R.card) {x g : G} (hx : x ∈ R)
    (hm : ∀ y ∈ S, w y ≤ w g) : w x ≤ w g := by
  by_cases e : S ⊆ R
  · exact hm x (by rwa [eq_of_subset_of_card_le e hc.ge])
  obtain ⟨y,hy,hr⟩ := not_subset.mp e
  exact (h x hx y hr).trans (hm y hy)

theorem draft_family (hold : Bool) (k : ℕ) (S R : Fin n → Finset G) (r : Fin n → Fin n → Fin n)
    (hs : ∀ t, (S t).card = k) (hc : ∀ i, (R i).card = k)
    (hb : ∀ i, Bottom (v i) (R i))
    (row : ∀ t, Function.Bijective (r t))
    (col : ∀ i, Function.Bijective (fun t => r t i)) :
    ∃ A : Fin n → Alloc (Fin n) G, (∀ t, Picks hold v (S t) (r t) (A t)) ∧
      ∀ i, val v i (R i) ≤ ∑ t, u v (A t) i := by
  induction k generalizing S R r with
  | zero =>
    refine ⟨fun _ _ => ∅, fun t => ?_, fun i => ?_⟩
    · rw [card_eq_zero.mp (hs t)]
      exact .nil _
    simp [u,val,card_eq_zero.mp (hc i)]
  | succ k ih =>
    choose a ha using fun t => (row t).2 0
    choose g hg best using fun t => exists_max_image (S t) (v (a t))
      (card_pos.mp (by rw [hs]; omega))
    choose x hx top using fun i => exists_max_image (R i) (v i)
      (card_pos.mp (by rw [hc]; omega))
    have next (f : Fin n → Fin n) (h : Function.Bijective f) :
        Function.Bijective (fun t => nextRank hold (k+1) (f t)) := by
      unfold nextRank
      by_cases hh : hold ∧ k+1 = 2
      · simpa [hh] using h
      simp only [if_neg hh]
      exact ⟨fun _ _ e => h.1 (sub_left_inj.mp e), fun y => by
        obtain ⟨t,ht⟩ := h.2 (y+1)
        exact ⟨t, by simp [ht]⟩⟩
    obtain ⟨A,hd,hw⟩ := ih (fun t => (S t).erase (g t)) (fun i => (R i).erase (x i))
      (fun t i => nextRank hold (k+1) (r t i))
      (fun t => by simp [card_erase_of_mem (hg t),hs])
      (fun i => by simp [card_erase_of_mem (hx i),hc])
      (by
        intro i y hy z hz
        by_cases e : z = x i
        · rw [e]; exact top i y (mem_erase.mp hy).2
        exact hb i y (mem_erase.mp hy).2 z (fun h => hz (mem_erase.mpr ⟨e,h⟩)))
      (fun t => next _ (row t)) (fun i => next _ (col i))
    refine ⟨fun t => give (A t) (a t) (g t),
      fun t => .pick (ha t) (hg t) (best t) (by rw [hs]; exact hd t), ?_⟩
    intro i
    obtain ⟨b,hb0⟩ := (col i).2 0
    change r b i = 0 at hb0
    have eq : ∀ t, i = a t ↔ t = b := by
      intro t
      exact ⟨fun h => (col i).1 (show r t i = r b i by rw [hb0,h,ha]),
        fun h => (row t).1 (by rw [h,ha,hb0])⟩
    have rb := (eq b).2 rfl
    have gb := best b
    rw [← rb] at gb
    have lower := (hb i).compare ((hs b).trans (hc i).symm) (hx i) gb
    have fresh : g b ∉ A b i := by
      have valid : ∀ {T p B}, Picks hold v T p B → Valid T B := by
        intro T p B D
        induction D with
        | nil => exact valid_empty
        | @pick T _ _ a g _ hg _ _ ih => simpa [hg] using ih.give (notMem_erase g T) a
      exact fun h => notMem_erase _ _ ((valid (hd b)).1 i h)
    have e : ∀ t, u v (give (A t) (a t) (g t)) i =
        u v (A t) i + if t = b then v i (g b) else 0 := by
      intro t
      by_cases ht : t = b
      · subst t; simp [u,give,rb,val,show g b ∉ A b (a b) by rwa [← rb],add_comm]
      simp [u,give,eq,ht]
    simp_rw [e]
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,if_true]
    unfold val
    rw [← sum_erase_add _ _ (hx i)]
    exact add_le_add (hw i) lower

theorem draft_price (v : Values (Fin n) G) (hn : NN v) [Fintype G] :
    ∃ A, Valid univ A ∧ EF1 v A ∧ (∃ t : Fin n, Draft v univ (fun i => i + t) A) ∧
      (∑ i, val v i univ) ≤ n * welfare v A := by
  obtain ⟨A,hd,hw⟩ := draft_family (v := v) false (Fintype.card G) (fun _ => univ)
    (fun _ => univ) (fun t i => i+t) (fun _ => card_univ) (fun _ => card_univ)
    (fun _ _ _ y hy => (hy (mem_univ y)).elim)
    (fun t => (Equiv.addRight t).bijective) (fun i => (Equiv.addLeft i).bijective)
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => welfare v (A t)) univ_nonempty
  have h := Draft.guarantee (hd t) hn (Equiv.addRight t).injective
  refine ⟨A t,h.1,h.2.1,⟨t,hd t⟩,?_⟩
  apply (sum_le_sum (s := univ) (fun i _ => hw i)).trans
  rw [sum_comm]
  simpa [welfare] using sum_le_sum (s := univ) ht
end FD
