import Fair.Nash
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace FD
set_option linter.unusedSectionVars false
variable {I G : Type} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : Values I G} {S : Finset G} {A B : Alloc I G}

theorem welfare_bound (ha : Valid S A) (w : G → ℝ)
    (h : ∀ i, ∀ g ∈ A i, v i g ≤ w g) : welfare v A ≤ ∑ g ∈ S, w g := by
  rw [← ha.sum w]
  exact sum_le_sum fun i _ => sum_le_sum (h i)

theorem optimum_po (opt : ∀ B, Valid S B → welfare v B ≤ welfare v A) : PO v S A := by
  intro B hb hw i
  by_contra ne
  exact (opt B hb).not_gt (sum_lt_sum (fun j _ => hw j)
    ⟨i,mem_univ _,lt_of_le_of_ne (hw i) ne⟩)

theorem binary_opt (hv : Binary v) (ha : Valid S A) (he : Efficient v A) :
    ∀ B, Valid S B → welfare v B ≤ welfare v A := by
  classical
  intro B hb
  let w := fun g => if ∃ i, v i g = 1 then (1 : ℝ) else 0
  have eq : welfare v A = ∑ g ∈ S, w g := by
    rw [← ha.sum w]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro g hg
    unfold w
    split
    · next h =>
      obtain ⟨j,hj⟩ := h
      exact (hv i g).resolve_left (he i g hg j (by rw [hj]; exact zero_lt_one)).ne'
    · next h => exact (hv i g).resolve_right (fun e => h ⟨i,e⟩)
  rw [eq]
  apply welfare_bound hb
  intro i g _
  rcases hv i g with h|h
  · rw [h]; unfold w; split <;> simp
  simp [w,show ∃ j, v j g = 1 from ⟨i,h⟩,h]

def Slack (v : Values I G) (A : Alloc I G) :=
  ∀ i j, val v i (A j) ≤ u v A i + 1

theorem Binary.slack (hv : Binary v) (h : EF1 v A) : Slack v A := by
  intro i j
  rcases h i j with b|⟨g,_,b⟩
  · linarith
  rcases hv i g with e|e <;> linarith

theorem Binary.efx (hv : Binary v) (h : Slack v A) : EFX v A := by
  intro i j g _ hp
  rw [(hv i g).resolve_left hp.ne']
  exact h i j

theorem binary_characterization (hv : Binary v) (ha : Valid S A) :
    EFX v A ∧ PO v S A ↔ Slack v A ∧ Efficient v A :=
  ⟨fun h => ⟨hv.slack (h.1.toEF1 hv.nn),h.2.efficient ha⟩,
   fun h => ⟨hv.efx h.1,optimum_po (binary_opt hv ha h.2)⟩⟩

theorem binary_zero (hv : Binary v) (ha : Valid S A) :
    EFX0 v A ∧ PO v S A ↔ Slack v A ∧ Efficient v A ∧
      ∀ i j, u v A i < val v i (A j) → ∀ g ∈ A j, v i g = 1 := by
  constructor
  · rintro ⟨h,p⟩
    have he : EFX v A := fun i j g hg _ => h i j g hg
    refine ⟨hv.slack (he.toEF1 hv.nn),p.efficient ha,?_⟩
    intro i j lt g hg
    exact (hv i g).resolve_left fun e => by linarith [h i j g hg]
  rintro ⟨s,e,h⟩
  refine ⟨?_,optimum_po (binary_opt hv ha e)⟩
  intro i j g hg
  rcases le_or_gt (val v i (A j)) (u v A i) with b|b
  · exact b.trans (le_add_of_nonneg_right (hv.nn i g))
  rw [h i j b g hg]
  exact s i j

theorem binary_exists [Nonempty I] [Fintype G] (hv : Binary v) (S : Finset G) :
    ∃ A, MNW v S A ∧ EFX v A ∧ PO v S A ∧
      ∀ B, Valid S B → welfare v B ≤ welfare v A := by
  obtain ⟨A,h⟩ := mnw_exists v S
  obtain ⟨f,p⟩ := caragiannis h hv.nn
  exact ⟨A,h,hv.efx (hv.slack f),p,binary_opt hv h.1 (p.efficient h.1)⟩

def split3 : Alloc (Fin 2) (Fin 3) := fun i => if i = 0 then {0} else {1,2}
def skew : Values (Fin 2) (Fin 3) := fun _ g => if g = 2 then 2 else 1

theorem split_valid : Valid univ split3 := by
  refine ⟨fun _ => subset_univ _,?_⟩
  intro g _
  fin_cases g
  · refine ⟨0,by decide,?_⟩; intro i; fin_cases i <;> decide
  · refine ⟨1,by decide,?_⟩; intro i; fin_cases i <;> decide
  · refine ⟨1,by decide,?_⟩; intro i; fin_cases i <;> decide

@[simp] theorem ne12 : (1 : Fin 3) ≠ 2 := by decide
@[simp] theorem ne02 : (0 : Fin 3) ≠ 2 := by decide

theorem strict_ef : EFX0 (fun _ _ => 1) split3 ∧ ¬EF (fun _ _ => 1) split3 := by
  constructor
  · intro i j g _; fin_cases i <;> fin_cases j <;> norm_num [val,u,split3]
  intro h
  have := h 0 1
  norm_num [val,u,split3] at this

theorem strict_efx : Positive skew ∧ EF1 skew split3 ∧ ¬EFX skew split3 := by
  refine ⟨by intro i g; unfold skew; split <;> norm_num,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact .inl le_rfl
    · exact .inr ⟨2,by decide,by norm_num [val,u,split3,skew]⟩
    · left; norm_num [val,u,split3,skew]
    exact .inl le_rfl
  intro h
  have := h 0 1 1 (by decide) (by norm_num [skew])
  norm_num [val,u,split3,skew] at this
end FD
