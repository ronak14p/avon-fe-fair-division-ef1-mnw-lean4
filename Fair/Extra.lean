import Fair.Draft
open Finset
noncomputable section
namespace FD
variable {n : ℕ} [NeZero n] {G : Type} [DecidableEq G]
variable {v : Values (Fin n) G}

-- Rank zero takes both final goods. The invariant concerns only agents
-- still active in this suffix of the sequence.
theorem Picks.suffix {S r A} (d : Picks true v S r A) (hn : NN v)
    (hr : Function.Injective r) (hs : S.card ≤ n + 1) :
    Valid S A ∧ (∀ j, (A j).card ≤ 2) ∧
    (∀ j, (A j).Nonempty → (r j).val < max 1 (S.card-1)) ∧
    ∀ i, (r i).val < S.card - 1 → ∀ j, ∀ x ∈ A j, val v i (A j) ≤ u v A i + v i x := by
  induction d with
  | nil => simp [valid_empty]
  | @pick T p B a g ha hg best _ ih =>
    have inj : Function.Injective (fun j => nextRank true T.card (p j)) := by
      intro i j e
      by_cases k : T.card = 2
      · exact hr (by simpa [nextRank,k] using e)
      apply hr
      simpa [nextRank,k] using e
    obtain ⟨hb,size,active,fair⟩ := ih inj (by rw [card_erase_of_mem hg]; omega)
    simp only [card_erase_of_mem hg,nextRank,true_and] at active fair
    have hv : Valid T (give B a g) := by simpa [hg] using hb.give (notMem_erase g T) a
    have last : T.card ≠ 2 → B a = ∅ := by
      intro nk
      by_contra e
      have h := active a (nonempty_iff_ne_empty.mpr e)
      have hm : ((0 : Fin n) - 1).val = n-1 := by
        cases n with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ k => simp [show (0 : Fin (k+1))-1 = Fin.last k by
                              apply sub_eq_iff_eq_add.mpr; simp]
      rw [if_neg nk,ha,hm] at h
      have hit := card_le_card (hb.1 a)
      rw [card_erase_of_mem hg] at hit
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      omega
    have nz (i) (hi : i ≠ a) : p i ≠ 0 := fun e => hi (hr (e.trans ha.symm))
    have pos (i) (hi : i ≠ a) : 0 < (p i).val :=
      Nat.pos_of_ne_zero (fun e => nz i hi (Fin.ext e))
    refine ⟨hv,?_,?_,?_⟩
    · intro j
      by_cases k : T.card = 2
      · exact (card_le_card (hv.1 j)).trans k.le
      by_cases e : j = a
      · simp [give,e,last k]
      simpa [give,e] using size j
    · intro j hj
      by_cases e : j = a
      · simp [e,ha]
      have h := active j (by simpa [give,e] using hj)
      by_cases k : T.card = 2
      · rw [if_pos k] at h; omega
      rw [if_neg k,Fin.val_sub_one_of_ne_zero (nz j e)] at h
      have b := card_le_card (hb.1 j)
      rw [card_erase_of_mem hg] at b
      have := card_pos.mpr (show (B j).Nonempty by simpa [give,e] using hj)
      omega
    intro i hi j x hx
    by_cases e : i = j
    · subst j; exact le_add_of_nonneg_right (hn i x)
    by_cases ia : i = a
    · subst i
      have ja := Ne.symm e
      have hxb : x ∈ B j := by simpa [give,ja] using hx
      have low : v a g ≤ u v (give B a g) a :=
        single_le_sum (fun y _ => hn a y) (by simp [give])
      have hsize : ((B j).erase x).card ≤ 1 := by
        rw [card_erase_of_mem hxb]; have := size j; omega
      have hsum := sum_le_card_nsmul ((B j).erase x) (v a) (v a g) (fun y hy =>
        best y (mem_erase.mp (hb.1 j (mem_erase.mp hy).2)).2)
      rw [nsmul_eq_mul] at hsum
      have le : (((B j).erase x).card : ℝ) ≤ 1 := by exact_mod_cast hsize
      rw [show give B a g j = B j by simp [give,ja],val,← sum_erase_add _ _ hxb]
      exact add_le_add_left (hsum.trans ((mul_le_of_le_one_left (hn _ _) le).trans low)) _
    have k : T.card ≠ 2 := by have := pos i ia; omega
    by_cases ja : j = a
    · subst j
      simp [give,last k] at hx
      subst x
      rw [show give B a g a = {g} by simp [give,last k],val,sum_singleton]
      exact le_add_of_nonneg_left (hn.val _ _)
    have ht := fair i (by
      rw [if_neg k,Fin.val_sub_one_of_ne_zero (nz i ia)]
      have := pos i ia
      omega) j x (by simpa [give,ja] using hx)
    simpa [give,ia,ja,u] using ht

theorem extra_good (v : Values (Fin n) G) (hn : NN v) [Fintype G]
    (hs : (univ : Finset G).card = n+1) :
    ∃ A, Valid univ A ∧ EFX0 v A ∧ (∑ i, val v i univ) ≤ n * welfare v A := by
  obtain ⟨A,hd,hw⟩ := draft_family (v := v) true (Fintype.card G) (fun _ => univ)
    (fun _ => univ) (fun t i => i+t) (fun _ => card_univ) (fun _ => card_univ)
    (by
      intro i x hx y hy
      exact (hy (mem_univ y)).elim)
    (fun t => (Equiv.addRight t).bijective) (fun i => (Equiv.addLeft i).bijective)
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => welfare v (A t)) univ_nonempty
  have h := (hd t).suffix hn (Equiv.addRight t).injective hs.le
  refine ⟨A t,h.1,fun i => h.2.2.2 i (by rw [hs]; simp),?_⟩
  apply (sum_le_sum (s := univ) (fun i _ => hw i)).trans
  rw [sum_comm]
  simpa [welfare] using sum_le_sum (s := univ) ht
end FD
