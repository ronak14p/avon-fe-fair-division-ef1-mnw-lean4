import Fair.Two
import Fair.Extra

open Finset
noncomputable section
namespace FD
variable {n : ℕ} [NeZero n] {G : Type} [DecidableEq G] [Fintype G]

def Covered (v : Values (Fin n) G) :=
  n = 2 ∨ Fintype.card G ≤ n+1 ∨ ∃ A, Valid univ A ∧ Consensus v A

theorem covered_average {v : Values (Fin n) G} (hp : Positive v) (hc : Covered v) :
    ∃ A, Valid univ A ∧ EFX v A ∧ (∑ i, val v i univ) ≤ n * welfare v A := by
  have reduce : (∃ A, Valid univ A ∧ EFX0 v A ∧ (∑ i, val v i univ) ≤ n * welfare v A) →
      ∃ A, Valid univ A ∧ EFX v A ∧ (∑ i, val v i univ) ≤ n * welfare v A := by
    rintro ⟨A,ha,hf,hw⟩
    exact ⟨A,ha,fun i j g hg _ => hf i j g hg,hw⟩
  rcases hc with e|h|⟨A,ha,hc⟩
  · subst n
    simpa using two_efx v hp.nn univ
  · apply reduce
    rcases h.eq_or_lt with e|l
    · exact extra_good v hp.nn (by rwa [card_univ])
    obtain ⟨A,ha,hf,_,hw⟩ := draft_price v hp.nn
    exact ⟨A,ha,small_efx hp ha hf (by rw [card_univ,Fintype.card_fin]; omega),hw⟩
  exact reduce (consensus_average ha hc)

def Wins (v : Values (Fin n) G) (A : Alloc (Fin n) G) (C : ℝ) :=
  ∀ B, Valid univ B → welfare v B ≤ C * welfare v A

-- The sharp coefficient is expressed as a threshold on admissible C.
def PriceOK (n : ℕ) [NeZero n] (stronger : Bool) (R C : ℝ) :=
  ∀ (G : Type) [DecidableEq G] [Fintype G] (v : Values (Fin n) G),
    Positive v → Spread R v → (stronger → Covered v) →
    ∃ A, Valid univ A ∧ (if stronger then EFX v A else EF1 v A) ∧ Wins v A C

theorem price_exact (R C : ℝ) (hr : 1 ≤ R) (stronger : Bool) :
    PriceOK n stronger R C ↔ (n : ℝ) * R ≤ C * (R + n - 1) := by
  constructor
  · intro ok
    obtain ⟨hp,hs,eq,b,_⟩ := flat_sharp (n := n) R hr
    obtain ⟨A,ha,hf,hw⟩ := ok _ _ hp hs (fun _ => .inr (.inl (by simp)))
    have f : EF1 (flat n R) A := by
      split at hf
      · exact hf.toEF1 hp.nn
      exact hf
    simpa [eq,b A ha f] using hw _ monopoly_valid
  intro h G _ _ v hp hs hc
  have family : ∃ A, Valid univ A ∧ (if stronger then EFX v A else EF1 v A) ∧
      (∑ i, val v i univ) ≤ n * welfare v A := by
    split
    · next he => exact covered_average hp (hc he)
    obtain ⟨A,ha,hf,_,hw⟩ := draft_price v hp.nn
    exact ⟨A,ha,hf,hw⟩
  obtain ⟨A,ha,hf,hw⟩ := family
  refine ⟨A,ha,hf,fun B hb => ?_⟩
  have p : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have b := spread_total hs hb
  rw [Fintype.card_fin] at b
  have aw : 0 ≤ welfare v A := sum_nonneg fun i _ => hp.nn.val i _
  apply le_of_mul_le_mul_left _ (show 0 < R+n-1 by linarith)
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ R by linarith),mul_le_mul_of_nonneg_right h aw]

def NashOK (n : ℕ) [NeZero n] (R C : ℝ) :=
  ∀ (G : Type) [DecidableEq G] [Fintype G] (v : Values (Fin n) G),
    Positive v → Spread R v → ∃ A, MNW v univ A ∧ Wins v A C

theorem nash_exact (hn : 2 ≤ n) (R C : ℝ) (hc : 1 ≤ C) :
    NashOK n R C ↔ R ≤ C := by
  constructor
  · intro ok
    by_contra! lt
    obtain ⟨v,hp,hs,b⟩ := mnw_sharp hn R C hc lt
    obtain ⟨A,ha,hw⟩ := ok _ v hp hs
    exact (b A ha).not_ge (hw _ monopoly_valid)
  intro le G _ _ v hp hs
  obtain ⟨A,h⟩ := mnw_exists v univ
  exact ⟨A,h,fun _ hb => (spread_bound hs h.1 hb).trans
    (mul_le_mul_of_nonneg_right le (sum_nonneg fun i _ => hp.nn.val i _))⟩

theorem strong_lower (hn : 2 ≤ n) (R C : ℝ) (hc : 1 ≤ C) (lt : C < R) :
    ∃ v : Values (Fin n) (Fin n), Positive v ∧ Spread R v ∧ ∃ A,
      MNW v univ A ∧ EFX0 v A ∧ EF1 v A ∧ ¬Wins v A C := by
  obtain ⟨v,hp,hs,b⟩ := mnw_sharp hn R C hc lt
  obtain ⟨A,h⟩ := mnw_exists v univ
  have f := h.fair hp.nn
  exact ⟨v,hp,hs,A,h,small_efx hp h.1 f card_univ.le,f,fun hw =>
    (b A h).not_ge (hw _ monopoly_valid)⟩

theorem unscaled_exact (C : ℝ) (hc : 1 ≤ C) (stronger : Bool) :
    (∀ (G : Type) [DecidableEq G] [Fintype G] (v : Values (Fin n) G),
      Positive v → (stronger → Covered v) →
      ∃ A, Valid univ A ∧ (if stronger then EFX v A else EF1 v A) ∧ Wins v A C)
    ↔ (n : ℝ) ≤ C := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨R,hr,b⟩ := flat_limit C hc lt
    have hp := (flat_sharp (n := n) R hr).1
    obtain ⟨A,ha,hf,hw⟩ := h _ _ hp (fun _ => .inr (.inl (by simp)))
    have f : EF1 (flat n R) A := by
      split at hf
      · exact hf.toEF1 hp.nn
      exact hf
    exact (b A ha f).not_ge (hw _ monopoly_valid)
  intro le G _ _ v hp hs
  have lift (A) (hw : (∑ i, val v i univ) ≤ n * welfare v A) : Wins v A C := by
    intro B hb
    have aw : 0 ≤ welfare v A := sum_nonneg fun i _ => hp.nn.val i _
    apply le_trans _ (hw.trans (mul_le_mul_of_nonneg_right le aw))
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (hb.1 i) (fun g _ _ => hp.nn i g)
  split
  · next he =>
    obtain ⟨A,ha,hf,hw⟩ := covered_average hp (hs he)
    exact ⟨A,ha,hf,lift A hw⟩
  obtain ⟨A,ha,hf,_,hw⟩ := draft_price v hp.nn
  exact ⟨A,ha,hf,lift A hw⟩
end FD
