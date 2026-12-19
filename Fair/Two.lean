import Fair.Sharp
import Mathlib.Data.Fintype.Prod

open Finset
noncomputable section
namespace FD
variable {G : Type} [DecidableEq G] [Fintype G]
variable {v : Values (Fin 2) G} {S : Finset G}

def gap (v : Values (Fin 2) G) (A : Alloc (Fin 2) G) (i : Fin 2) :=
  |val v i (A 0) - val v i (A 1)|

omit [DecidableEq G] [Fintype G] in
theorem gap_eq (v : Values (Fin 2) G) (A : Alloc (Fin 2) G) (i j k : Fin 2) (ne : j ≠ k) :
    gap v A i = |val v i (A j) - val v i (A k)| := by
  fin_cases j <;> fin_cases k <;> first | exact (ne rfl).elim | rfl | exact abs_sub_comm _ _

theorem two_efx (v : Values (Fin 2) G) (_hn : NN v) (S : Finset G) :
    ∃ A, Valid S A ∧ EFX v A ∧ (∑ i, val v i S) ≤ 2 * welfare v A := by
  classical
  obtain ⟨X,hx⟩ := valid_exists (I := Fin 2) S
  let D := univ.filter (fun p : Alloc (Fin 2) G × Fin 2 => Valid S p.1)
  obtain ⟨⟨B,i⟩,hb,hm⟩ := exists_min_image D (fun p => gap v p.1 p.2)
    ⟨(X,0),mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have valid : Valid S B := (mem_filter.mp hb).2
  have minB (A) (ha : Valid S A) (k) : gap v B i ≤ gap v A k :=
    hm (A,k) (mem_filter.mpr ⟨mem_univ _,ha⟩)
  obtain ⟨j,ne⟩ : ∃ j : Fin 2, i ≠ j := by
    fin_cases i
    · exact ⟨1, by decide⟩
    exact ⟨0, by decide⟩
  have pair : (univ : Finset (Fin 2)) = {i,j} := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
  have oriented : ∃ A, Valid S A ∧ gap v A i = gap v B i ∧ val v j (A i) ≤ val v j (A j) := by
    rcases le_total (val v j (B i)) (val v j (B j)) with h|h
    · exact ⟨B,valid,rfl,h⟩
    refine ⟨_,valid.permute (Equiv.swap i j),?_,by simpa using h⟩
    rw [gap_eq _ _ _ i j ne, gap_eq v B i i j ne]
    simp [abs_sub_comm]
  obtain ⟨A,ha,eq,choose⟩ := oriented
  have minA (C) (hc : Valid S C) (k) := eq.le.trans (minB C hc k)
  refine ⟨A,ha,?_,?_⟩
  · intro k l g hg hp
    by_cases e : k = l
    · subst l; exact le_add_of_nonneg_right hp.le
    have cases2 (x : Fin 2) : x = i ∨ x = j := by
      have h : x ∈ ({i,j} : Finset _) := pair ▸ mem_univ x
      simpa using h
    rcases cases2 k with rfl|rfl <;> rcases cases2 l with rfl|rfl
    · contradiction
    · by_contra! bad
      obtain ⟨C,hc,ci,cj,_⟩ := transfer ha (fun _ => v k) ne hg
      have low := minA C hc k
      rw [gap_eq _ _ _ k l ne, gap_eq _ _ _ k l ne] at low
      change val v k (C k) = val v k (A k) + v k g at ci
      change val v k (C l) = val v k (A l) - v k g at cj
      unfold u at bad
      rw [ci,cj,abs_of_nonpos (by linarith : val v k (A k) - val v k (A l) ≤ 0)] at low
      exact low.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · exact choose.trans (le_add_of_nonneg_right hp.le)
    contradiction
  have low := minA A ha j
  rw [gap_eq _ _ _ j i ne.symm, gap_eq _ _ _ j i ne.symm,abs_of_nonneg (sub_nonneg.mpr choose)] at low
  have hi (k) := ha.sum (v k)
  simp only [pair,sum_pair ne] at hi
  unfold welfare u
  rw [pair,sum_pair ne,sum_pair ne]
  unfold val at *
  linarith [(abs_le.mp low).2,hi i,hi j]
end FD
