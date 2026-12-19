import Fair.Binary
import Fair.Draft
import Fair.Cycles

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
variable {v : Values I G} {S : Finset G} {A B : Alloc I G} {R : ℝ}
def Spread (R : ℝ) (v : Values I G) := ∀ i j g, v i g ≤ R * v j g

theorem spread_bound (h : Spread R v) (ha : Valid S A) (hb : Valid S B) :
    welfare v B ≤ R * welfare v A := by
  classical
  choose f hf using fun g : ↥S => ha.2 g g.property
  let w := fun g => if hg : g ∈ S then R * v (f ⟨g,hg⟩) g else 0
  have eq : R * welfare v A = ∑ g ∈ S, w g := by
    rw [← ha.sum w,welfare,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [u,val,mul_sum]
    apply sum_congr rfl
    intro g hg
    have hs := ha.1 i hg
    simp [w,hs,← (hf ⟨g,hs⟩).2 i hg]
  rw [eq]
  apply welfare_bound hb
  intro i g hg
  simp only [w,dif_pos (hb.1 i hg)]
  exact h _ _ _

theorem spread_total (h : Spread R v) (hb : Valid S B) :
    (R + Fintype.card I - 1) * welfare v B ≤ R * ∑ i, val v i S := by
  let w := fun g => ∑ i, v i g
  have bound (i : I) (g : G) : (R + Fintype.card I - 1) * v i g ≤ R * w g := by
    have s := sum_le_sum (s := univ.erase i) (fun j _ => h i j g)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,← mul_sum,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one] at s
    unfold w
    rw [← sum_erase_add _ _ (mem_univ i)]
    linarith
  have e : (∑ i, val v i S) = ∑ g ∈ S, w g := sum_comm
  rw [e,← hb.sum w,welfare,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [u,val,mul_sum,mul_sum]
  exact sum_le_sum (fun g _ => bound i g)

variable {n : ℕ} [NeZero n]

theorem ef1_frontier [Fintype G] {v : Values (Fin n) G} (hn : NN v)
    (hr : 1 ≤ R) (h : Spread R v) :
    ∃ A, Valid univ A ∧ EF1 v A ∧ ∀ B, Valid univ B →
      (R + n - 1) * welfare v B ≤ n * R * welfare v A := by
  obtain ⟨A,ha,hf,_,hw⟩ := draft_price v hn
  refine ⟨A,ha,hf,fun B hb => ?_⟩
  have b := spread_total h hb
  rw [Fintype.card_fin] at b
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ R by linarith)]

theorem ef1_unscaled [Fintype G] {v : Values (Fin n) G} (hn : NN v) :
    ∃ A, Valid univ A ∧ EF1 v A ∧ ∀ B, Valid univ B →
      welfare v B ≤ n * welfare v A := by
  obtain ⟨A,ha,hf,_,hw⟩ := draft_price v hn
  refine ⟨A,ha,hf,fun B hb => le_trans ?_ hw⟩
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (hb.1 i) (fun g _ _ => hn i g)

theorem small_bundles (hn : Positive v) (ha : Valid S A) (hf : EF1 v A)
    (hc : S.card ≤ Fintype.card I) : ∀ j, (A j).card ≤ 1 := by
  by_cases emp : ∃ i, A i = ∅
  · obtain ⟨i,hi⟩ := emp
    have z : u v A i = 0 := by simp [u,val,hi]
    intro j
    by_contra! bad
    have hp := sum_pos (s := A j) (fun g _ => hn i g) (card_pos.mp (by omega))
    rcases hf i j with h|⟨g,hg,h⟩
    · exact hp.not_ge (h.trans z.le)
    have ep := sum_pos (s := (A j).erase g) (fun x _ => hn i x)
      (card_pos.mp (by rw [card_erase_of_mem hg]; omega))
    unfold val at h
    linarith [sum_erase_add (A j) (v i) hg]
  push Not at emp
  intro j
  by_contra! bad
  have b : (∑ _ : I, (1 : ℝ)) < ∑ i, ((A i).card : ℝ) := by
    exact sum_lt_sum (fun i _ => by exact_mod_cast card_pos.mpr (emp i))
      ⟨j,mem_univ _,by exact_mod_cast bad⟩
  rw [ha.count] at b
  simp at b
  omega

theorem small_efx (hn : Positive v) (ha : Valid S A) (hf : EF1 v A)
    (hc : S.card ≤ Fintype.card I) : EFX0 v A := by
  intro i j g hg
  have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr hg)
    (by rw [card_singleton]; exact small_bundles hn ha hf hc j)
  rw [← e,val,sum_singleton]
  exact le_add_of_nonneg_left (hn.nn.val i _)

-- A common EFX partition works for all labelings.
def Consensus (v : Values I G) (A : Alloc I G) :=
  ∀ i j k, ∀ g ∈ A j, val v i (A j) ≤ val v i (A k) + v i g

theorem consensus_average {v : Values (Fin n) G} {A : Alloc (Fin n) G}
    (ha : Valid S A) (hc : Consensus v A) :
    ∃ B, Valid S B ∧ EFX0 v B ∧ (∑ i, val v i S) ≤ n * welfare v B := by
  let B := fun t => A ∘ (Equiv.addRight t)
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => welfare v (B t)) univ_nonempty
  refine ⟨B t,ha.permute _,fun i j => hc i (j+t) (i+t),?_⟩
  have e : (∑ t, welfare v (B t)) = ∑ i, val v i S := by
    unfold welfare
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [val,← ha.sum (v i)]
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  rw [← e]
  simpa using sum_le_sum (s := univ) ht

theorem efx_frontier {v : Values (Fin n) G} {A : Alloc (Fin n) G}
    (ha : Valid S A) (hc : Consensus v A) (hr : 1 ≤ R) (h : Spread R v) :
    ∃ X, Valid S X ∧ EFX0 v X ∧ ∀ B, Valid S B →
      (R + n - 1) * welfare v B ≤ n * R * welfare v X := by
  obtain ⟨X,hx,hf,hw⟩ := consensus_average ha hc
  refine ⟨X,hx,hf,fun B hb => ?_⟩
  have b := spread_total h hb
  rw [Fintype.card_fin] at b
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ R by linarith)]

def ray (a : I → ℝ) (w : G → ℝ) : Values I G := fun i g => a i * w g

theorem ray_consensus [Nonempty I] (a : I → ℝ) (w : G → ℝ) (S : Finset G)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ g, 0 ≤ w g) :
    ∃ A, Valid S A ∧ Consensus (ray a w) A := by
  induction S using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ht
    · subst T; exact ⟨_,valid_empty,by simp [Consensus]⟩
    obtain ⟨x,hx,low⟩ := exists_min_image T w ht
    obtain ⟨A,hv,hc⟩ := ih (T.erase x) (erase_ssubset hx)
    obtain ⟨b,_,hb⟩ := exists_min_image univ (fun j => ∑ g ∈ A j, w g) univ_nonempty
    have fresh : x ∉ A b := fun h => notMem_erase _ _ (hv.1 b h)
    refine ⟨give A b x,by simpa [hx] using hv.give (notMem_erase x T) b,?_⟩
    intro i j k g hg
    have inc : val (ray a w) i (A k) ≤ val (ray a w) i (give A b x k) := by
      by_cases e : k = b
      · simp [e,give,val,fresh,ray,mul_nonneg (ha i) (hw x)]
      simp [give,e]
    by_cases e : j = b
    · subst j
      have hgt : g ∈ T := by
        simp only [give,if_true,mem_insert] at hg
        rcases hg with rfl|h
        · exact hx
        exact (mem_erase.mp (hv.1 b h)).2
      have l : val (ray a w) i (A b) ≤ val (ray a w) i (A k) := by
        simpa [val,ray,mul_sum] using mul_le_mul_of_nonneg_left (hb k (mem_univ _)) (ha i)
      simp only [give,if_true,val,sum_insert fresh] at *
      linarith [show ray a w i x ≤ ray a w i g from mul_le_mul_of_nonneg_left (low g hgt) (ha i)]
    simp only [give,if_neg e] at hg ⊢
    exact (hc i j k g hg).trans (add_le_add_left inc _)
end FD
