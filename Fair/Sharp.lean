import Fair.Frontier

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n]

abbrev Square (n : ℕ) := Alloc (Fin n) (Fin n)
def monopoly (n : ℕ) [NeZero n] : Square n := fun i => if i = 0 then univ else ∅

theorem monopoly_valid : Valid univ (monopoly n) := by
  refine ⟨fun _ => subset_univ _,fun g _ => ⟨0,by simp [monopoly],?_⟩⟩
  intro j hj
  by_contra h
  simp [monopoly,h] at hj

theorem monopoly_value (v : Values (Fin n) (Fin n)) :
    welfare v (monopoly n) = val v 0 univ := by
  unfold welfare
  rw [sum_eq_single 0]
  · simp [u,monopoly]
  · intro i _ hi; simp [u,monopoly,hi,val]
  simp

theorem singles {v : Values (Fin n) (Fin n)} {A : Square n} (hv : Positive v)
    (ha : Valid univ A) (hf : EF1 v A) : ∀ i, ∃ g, A i = {g} := by
  have b := small_bundles hv ha hf card_univ.le
  intro i
  apply card_eq_one.mp
  by_contra e
  have h : (∑ j, ((A j).card : ℝ)) < ∑ _ : Fin n, (1 : ℝ) :=
    sum_lt_sum (fun j _ => by exact_mod_cast b j)
      ⟨i,mem_univ _,by exact_mod_cast lt_of_le_of_ne (b i) e⟩
  rw [ha.count] at h
  simp at h

def flat (n : ℕ) [NeZero n] (R : ℝ) : Values (Fin n) (Fin n) :=
  fun i _ => if i = 0 then R else 1

theorem flat_sharp (R : ℝ) (hr : 1 ≤ R) :
    Positive (flat n R) ∧ Spread R (flat n R) ∧
    welfare (flat n R) (monopoly n) = n * R ∧
    (∀ A, Valid univ A → EF1 (flat n R) A → welfare (flat n R) A = R + n - 1) ∧
    ∃ A, Valid univ A ∧ Consensus (flat n R) A := by
  have hp : Positive (flat n R) := by intro i g; unfold flat; split <;> linarith
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro i j g; unfold flat; split_ifs <;> nlinarith
  · rw [monopoly_value]; simp [val,flat]
  · intro A ha hf
    have eq : ∀ i, u (flat n R) A i = 1 + if i = 0 then R-1 else 0 := by
      intro i
      obtain ⟨g,hg⟩ := singles hp ha hf i
      simp only [u,hg,val,sum_singleton,flat]
      split <;> ring
    unfold welfare
    simp_rw [eq]
    rw [sum_add_distrib]
    simp
    ring
  have hc := ray_consensus (fun i : Fin n => if i = 0 then R else 1)
    (fun _ : Fin n => (1 : ℝ)) univ (by intro i; split <;> linarith) (by simp)
  rw [show flat n R = ray (fun i : Fin n => if i = 0 then R else 1) (fun _ : Fin n => 1) by funext i g; simp [flat,ray]]
  exact hc

theorem flat_limit (C : ℝ) (hc : 1 ≤ C) (lt : C < n) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ A, Valid univ A → EF1 (flat n R) A →
      C * welfare (flat n R) A < welfare (flat n R) (monopoly n) := by
  let R := 1 + C * n / (n-C)
  have pos : 0 < (n : ℝ) - C := by linarith
  have hr : 1 ≤ R := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) pos.le)
  obtain ⟨_,_,e,h,_⟩ := flat_sharp (n := n) R hr
  refine ⟨R,hr,fun A ha hf => ?_⟩
  rw [e,h A ha hf]
  have eq : (R - 1) * (n-C) = C * n := by
    unfold R
    rw [add_sub_cancel_left,div_mul_cancel₀ _ pos.ne']
  linarith

-- The exceptional agent's relative advantage is smaller on the large good.
def spike (n : ℕ) [NeZero n] (R r t : ℝ) : Values (Fin n) (Fin n) :=
  fun i g => if g = 0 then (if i = 0 then r else 1) else
    (if i = 0 then R * t else t)

theorem spike_data {R r t : ℝ} (hr : 1 ≤ r) (lt : r < R) (ht : 0 < t) :
    Positive (spike n R r t) ∧ Spread R (spike n R r t) := by
  have h : 0 < R := by linarith
  have q : t ≤ R * t := le_mul_of_one_le_left ht.le (by linarith)
  constructor
  · intro i g; unfold spike; split_ifs <;> linarith
  intro i j g
  unfold spike
  split_ifs <;> nlinarith [mul_le_mul_of_nonneg_left q h.le]

theorem spike_loss (hn : 2 ≤ n) {R r t : ℝ} (hr : 1 ≤ r) (lt : r < R) (ht : 0 < t)
    {A : Square n} (h : MNW (spike n R r t) univ A) :
    welfare (spike n R r t) A ≤ 1 + n * (R * t) := by
  let v := spike n R r t
  have hp : Positive v := (spike_data hr lt ht).1
  have sing := singles hp h.1 (h.fair hp.nn)
  have miss : 0 ∉ A 0 := by
    intro big
    obtain ⟨x,hx⟩ := sing 0
    rw [hx,mem_singleton] at big
    rw [← big] at hx
    let j : Fin n := ⟨1,by omega⟩
    have ne : j ≠ 0 := by intro e; have := congrArg Fin.val e; simp [j] at this
    obtain ⟨y,hy⟩ := sing j
    have ny : y ≠ 0 := fun e => ne (h.1.unique (g := y) (by simp [hy]) (by simp [hx,e]))
    have p := h.pair hp.nn (h.1.permute (Equiv.swap 0 j)) ne.symm
      (fun k k0 kj => by simp [u,Equiv.swap_apply_of_ne_of_ne k0 kj])
    simp [u,hx,hy,val,spike,ne,ny] at p
    exact (mul_lt_mul_of_pos_right lt ht).not_ge p
  let w := fun g : Fin n => R*t + if g = 0 then (1 : ℝ) else 0
  have q := le_mul_of_one_le_left ht.le (show 1 ≤ R by linarith)
  have b : welfare v A ≤ ∑ g, w g := by
    apply welfare_bound h.1
    intro i g hg
    by_cases eg : g = 0
    · have ei : i ≠ 0 := by rintro rfl; subst g; contradiction
      simp [v,spike,w,eg,ei]; linarith
    simp only [v,spike,w,if_neg eg,add_zero]
    split <;> first | exact q | exact le_rfl
  unfold w at b
  rw [sum_add_distrib] at b
  simpa [add_comm,v] using b

theorem mnw_sharp (hn : 2 ≤ n) (R C : ℝ) (hc : 1 ≤ C) (lt : C < R) :
    ∃ v : Values (Fin n) (Fin n), Positive v ∧ Spread R v ∧
      ∀ A, MNW v univ A → C * welfare v A < welfare v (monopoly n) := by
  let r := (C+R)/2
  have cr : C < r := by unfold r; linarith
  have hr : 1 ≤ r := hc.trans cr.le
  have lr : r < R := by unfold r; linarith
  have pc : 0 < C := by linarith
  have pr : 0 < R := by linarith
  have pn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  let t := (r-C)/(2*C*n*R)
  have ht : 0 < t := div_pos (sub_pos.mpr cr) (by positivity)
  obtain ⟨hp,hs⟩ := spike_data (n := n) hr lr ht
  refine ⟨_,hp,hs,fun A ha => ?_⟩
  have b := mul_le_mul_of_nonneg_left (spike_loss hn hr lr ht ha) pc.le
  have eq : t * (2*C*n*R) = r-C := div_mul_cancel₀ _ (by positivity)
  have m : r ≤ welfare (spike n R r t) (monopoly n) := by
    rw [monopoly_value]
    have h := single_le_sum (f := spike n R r t 0)
      (fun g _ => (hp 0 g).le) (mem_univ (0 : Fin n))
    simpa [val,spike] using h
  linarith
end FD
