import Fair.Core

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : Values I G} {S : Finset G} {A B : Alloc I G}

def support (v : Values I G) (A : Alloc I G) := univ.filter (fun i => 0 < u v A i)
def factor (x : ℝ) := if 0 < x then x else 1
def score (v : Values I G) (A : Alloc I G) := ∏ i, factor (u v A i)
def MNW (v : Values I G) (S : Finset G) (A : Alloc I G) :=
  Valid S A ∧ ∀ B, Valid S B →
    (support v B).card ≤ (support v A).card ∧
    ((support v B).card = (support v A).card → score v B ≤ score v A)

theorem factor_pos (x : ℝ) : 0 < factor x := by
  unfold factor
  split <;> first | assumption | exact zero_lt_one

theorem mnw_exists [Nonempty I] [Fintype G] (v : Values I G) (S : Finset G) :
    ∃ A, MNW v S A := by
  classical
  obtain ⟨B,hb⟩ := valid_exists (I := I) S
  let D := univ.filter (fun A : Alloc I G => Valid S A)
  obtain ⟨C,hc,hm⟩ := exists_max_image D (fun A => (support v A).card)
    ⟨B,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  obtain ⟨A,ha,hn⟩ := exists_max_image
    (D.filter (fun A => (support v A).card = (support v C).card)) (score v)
    ⟨C,mem_filter.mpr ⟨hc,rfl⟩⟩
  obtain ⟨had,e⟩ := mem_filter.mp ha
  refine ⟨A,(mem_filter.mp had).2, fun X hx => ?_⟩
  have hd : X ∈ D := mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [e]
  exact ⟨hm X hd,fun he => hn X (mem_filter.mpr ⟨hd,he⟩)⟩

theorem MNW.compare (h : MNW v S A) (hb : Valid S B)
    (hp : ∀ i, 0 < u v A i → 0 < u v B i) :
    support v A = support v B ∧ score v B ≤ score v A := by
  have e := eq_of_subset_of_card_le (show support v A ⊆ support v B from
    fun i hi => mem_filter.mpr ⟨mem_univ _,hp i (mem_filter.mp hi).2⟩) (h.2 B hb).1
  exact ⟨e,(h.2 B hb).2 (by rw [e])⟩

theorem MNW.pareto (h : MNW v S A) (hn : NN v) : PO v S A := by
  intro B hb hw i
  obtain ⟨e,hs⟩ := h.compare hb (fun j hj => hj.trans_le (hw j))
  have eq (j) : 0 < u v B j ↔ 0 < u v A j := by
    simpa [support] using (show j ∈ support v B ↔ j ∈ support v A by rw [e])
  by_contra ne
  have lt := lt_of_le_of_ne (hw i) ne
  have pi := (eq i).mp ((hn.val i _).trans_lt lt)
  apply hs.not_gt
  apply prod_lt_prod (fun _ _ => factor_pos _)
  · intro j _
    simp only [factor,eq]
    split
    · exact hw j
    exact le_rfl
  exact ⟨i,mem_univ _,by simpa [factor,eq,pi] using lt⟩

-- Moving a good changes exactly two utilities.
theorem transfer (ha : Valid S A) (v : Values I G) {i j : I} (ne : i ≠ j)
    {g : G} (hg : g ∈ A j) :
    ∃ B, Valid S B ∧ u v B i = u v A i + v i g ∧ u v B j = u v A j - v j g ∧
      ∀ k, k ≠ i → k ≠ j → u v B k = u v A k := by
  let C := fun k => (A k).erase g
  have hv : Valid (S.erase g) C := by
    refine ⟨fun k => erase_subset_erase _ (ha.1 k),fun x hx => ?_⟩
    have ne : x ≠ g := (mem_erase.mp hx).1
    obtain ⟨k,hk,hu⟩ := ha.2 x (mem_erase.mp hx).2
    exact ⟨k,mem_erase.mpr ⟨ne,hk⟩, fun l hl => hu l (mem_erase.mp hl).2⟩
  have e (k) (hk : k ≠ j) : g ∉ A k := fun h => hk (ha.unique h hg)
  refine ⟨give C i g,by simpa [ha.1 j hg] using hv.give (notMem_erase g S) i,?_,?_,?_⟩
  · simp [u,give,C,val,e i ne,add_comm]
  · simp only [u,give,if_neg ne.symm,C,val]
    exact eq_sub_iff_add_eq.mpr (sum_erase_add _ _ hg)
  intro k ki kj
  simp [u,give,ki,C,e k kj]

def Efficient (v : Values I G) (A : Alloc I G) :=
  ∀ j, ∀ g ∈ A j, ∀ i, 0 < v i g → 0 < v j g

theorem PO.efficient (h : PO v S A) (ha : Valid S A) : Efficient v A := by
  intro j g hg i hi
  by_contra! hj
  have ne : i ≠ j := by rintro rfl; linarith
  obtain ⟨B,hb,bi,bj,bk⟩ := transfer ha v ne hg
  have hw : ∀ k, u v A k ≤ u v B k := by
    intro k
    by_cases ki : k = i
    · rw [ki,bi]; linarith
    by_cases kj : k = j
    · rw [kj,bj]; linarith
    rw [bk k ki kj]
  linarith [h B hb hw i]

theorem MNW.pair (h : MNW v S A) (hn : NN v) (hb : Valid S B) {i j : I}
    (ne : i ≠ j) (bk : ∀ k, k ≠ i → k ≠ j → u v B k = u v A k) :
    u v B i * u v B j ≤ u v A i * u v A j := by
  by_contra! lt
  have pos := (mul_nonneg (hn.val i (A i)) (hn.val j (A j))).trans_lt lt
  have pi : 0 < u v B i := pos_of_mul_pos_left pos (hn.val j _)
  have pj : 0 < u v B j := pos_of_mul_pos_right pos (hn.val i _)
  obtain ⟨eq,sc⟩ := h.compare hb (by
    intro k hk
    by_cases ki : k = i
    · rwa [ki]
    by_cases kj : k = j
    · rwa [kj]
    rwa [bk k ki kj])
  have ai : 0 < u v A i := (mem_filter.mp (show i ∈ support v A by
    rw [eq]; exact mem_filter.mpr ⟨mem_univ _,pi⟩)).2
  have aj : 0 < u v A j := (mem_filter.mp (show j ∈ support v A by
    rw [eq]; exact mem_filter.mpr ⟨mem_univ _,pj⟩)).2
  let D := (univ.erase i).erase j
  have decomp (X : Alloc I G) (xi : 0 < u v X i) (xj : 0 < u v X j) :
      score v X = (∏ k ∈ D, factor (u v X k)) * (u v X i * u v X j) := by
    unfold score
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _
      (show j ∈ univ.erase i by simp [ne.symm])]
    rw [show factor (u v X i) = _ from if_pos xi,show factor (u v X j) = _ from if_pos xj]
    unfold D
    ring
  have same : (∏ k ∈ D, factor (u v B k)) = ∏ k ∈ D, factor (u v A k) := by
    apply prod_congr rfl
    intro k hk
    rw [bk k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [decomp B pi pj,decomp A ai aj,same] at sc
  exact sc.not_gt (mul_lt_mul_of_pos_left lt (prod_pos fun _ _ => factor_pos _))

theorem MNW.fair (h : MNW v S A) (hn : NN v) : EF1 v A := by
  intro i j
  by_contra! bad
  obtain ⟨envy,fail⟩ := bad
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ envy
  have pos := (hn.val i (A i)).trans_lt envy
  obtain ⟨x,hx,nz⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have px := (h.pareto hn).efficient h.1 j x hx i (lt_of_le_of_ne (hn i x) (Ne.symm nz))
  have bound (g) (hg : g ∈ A j) :
      v i g * u v A j ≤ (u v A i + v i g) * v j g := by
    obtain ⟨B,hb,bi,bj,bk⟩ := transfer h.1 v ne hg
    have b := h.pair hn hb ne bk
    rw [bi,bj] at b
    linarith
  have badsum : (∑ g ∈ A j, v i g * u v A j) <
      ∑ g ∈ A j, val v i (A j) * v j g :=
    sum_lt_sum (fun g hg => (bound g hg).trans
      (mul_le_mul_of_nonneg_right (fail g hg).le (hn j g)))
      ⟨x,hx,(bound x hx).trans_lt (mul_lt_mul_of_pos_right (fail x hx) px)⟩
  rw [← sum_mul,← mul_sum] at badsum
  exact lt_irrefl _ badsum

theorem caragiannis (h : MNW v S A) (hn : NN v) : EF1 v A ∧ PO v S A :=
  ⟨h.fair hn,h.pareto hn⟩
end FD
