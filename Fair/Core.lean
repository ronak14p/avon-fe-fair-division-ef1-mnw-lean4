import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Fin.Basic

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace FD
variable {I G : Type} [DecidableEq I] [DecidableEq G]

abbrev Alloc (I G : Type) := I → Finset G
abbrev Values (I G : Type) := I → G → ℝ
def Valid (S : Finset G) (A : Alloc I G) : Prop :=
  (∀ i, A i ⊆ S) ∧ ∀ g ∈ S, ∃! i, g ∈ A i

def val (v : Values I G) (i : I) (S : Finset G) := ∑ g ∈ S, v i g
def u (v : Values I G) (A : Alloc I G) (i : I) := val v i (A i)
def NN (v : Values I G) := ∀ i g, 0 ≤ v i g
def Positive (v : Values I G) := ∀ i g, 0 < v i g
def Binary (v : Values I G) := ∀ i g, v i g = 0 ∨ v i g = 1

def EF (v : Values I G) (A : Alloc I G) :=
  ∀ i j, val v i (A j) ≤ u v A i
def EF1 (v : Values I G) (A : Alloc I G) :=
  ∀ i j, val v i (A j) ≤ u v A i ∨ ∃ g ∈ A j, val v i (A j) ≤ u v A i + v i g
def EFX (v : Values I G) (A : Alloc I G) :=
  ∀ i j, ∀ g ∈ A j, 0 < v i g → val v i (A j) ≤ u v A i + v i g
def EFX0 (v : Values I G) (A : Alloc I G) :=
  ∀ i j, ∀ g ∈ A j, val v i (A j) ≤ u v A i + v i g
def PO (v : Values I G) (S : Finset G) (A : Alloc I G) :=
  ∀ B, Valid S B → (∀ i, u v A i ≤ u v B i) → ∀ i, u v A i = u v B i

variable [Fintype I]
def welfare (v : Values I G) (A : Alloc I G) := ∑ i, u v A i
def PROP (v : Values I G) (S : Finset G) (A : Alloc I G) :=
  ∀ i, val v i S ≤ Fintype.card I * u v A i
def PROP1 (v : Values I G) (S : Finset G) (A : Alloc I G) :=
  ∀ i, val v i S ≤ Fintype.card I * u v A i ∨
    ∃ g ∈ S \ A i, val v i S ≤ Fintype.card I * (u v A i + v i g)

variable {v : Values I G} {S : Finset G} {A : Alloc I G}

theorem Valid.unique (h : Valid S A) {i j : I} {g : G}
    (hi : g ∈ A i) (hj : g ∈ A j) : i = j :=
  (h.2 g (h.1 i hi)).unique hi hj

theorem Valid.sum (h : Valid S A) (w : G → ℝ) :
    (∑ i, ∑ g ∈ A i, w g) = ∑ g ∈ S, w g := by
  classical
  choose f hf using fun g : ↥S => h.2 g g.property
  by_cases he : Nonempty I
  case neg =>
    have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg => he ⟨f ⟨g,hg⟩⟩
    have : IsEmpty I := not_nonempty_iff.mp he
    simp [hs]
  let b : I := Classical.choice he
  let p := fun g => if hg : g ∈ S then f ⟨g,hg⟩ else b
  rw [← sum_fiberwise S p w]
  apply sum_congr rfl
  intro i _
  have e : A i = S.filter (fun g => p g = i) := by
    ext g
    by_cases hg : g ∈ S
    · simp only [mem_filter, hg, true_and, p, dif_pos]
      exact ⟨fun hi => ((hf ⟨g,hg⟩).2 i hi).symm, fun he => he ▸ (hf ⟨g,hg⟩).1⟩
    · simp [hg, show g ∉ A i from fun hm => hg (h.1 i hm)]
  rw [e]

theorem Valid.count (h : Valid S A) :
    (∑ i, ((A i).card : ℝ)) = S.card := by
  simpa using h.sum (fun _ => 1)

theorem NN.val (h : NN v) (i : I) (T : Finset G) : 0 ≤ FD.val v i T :=
  sum_nonneg fun g _ => h i g

theorem Positive.nn (h : Positive v) : NN v := fun i g => (h i g).le

theorem Binary.nn (h : Binary v) : NN v := by
  intro i g
  rcases h i g with e|e <;> simp [e]

theorem EF.toEFX (h : EF v A) : EFX v A :=
  fun i j _ _ hp => (h i j).trans (le_add_of_nonneg_right hp.le)

theorem EFX.toEF1 (h : EFX v A) (hn : NN v) : EF1 v A := by
  intro i j
  by_cases hp : ∃ g ∈ A j, 0 < v i g
  · obtain ⟨g,hg,hp⟩ := hp
    exact .inr ⟨g,hg,h i j g hg hp⟩
  · push Not at hp
    exact .inl ((sum_nonpos (hp)).trans (hn.val i _))

theorem EF.toPROP (h : EF v A) (ha : Valid S A) : PROP v S A := by
  intro i
  simpa [val, ha.sum (v i)] using
    sum_le_sum (s := univ) (fun j _ => h i j)

theorem EF1.toPROP1 (h : EF1 v A) (ha : Valid S A) (hn : NN v) :
    PROP1 v S A := by
  intro i
  by_cases hx : (S \ A i).Nonempty
  · obtain ⟨g,hg,hm⟩ := exists_max_image _ (v i) hx
    refine .inr ⟨g,hg,?_⟩
    have b : ∀ j, val v i (A j) ≤ u v A i + v i g := by
      intro j
      by_cases e : j = i
      · subst j
        exact le_add_of_nonneg_right (hn i g)
      rcases h i j with ht|⟨x,hx',ht⟩
      · exact ht.trans (le_add_of_nonneg_right (hn i g))
      exact ht.trans (add_le_add_right (hm x (mem_sdiff.mpr
        ⟨ha.1 j hx', fun hi => e (ha.unique hx' hi)⟩)) _)
    simpa [val, ha.sum (v i)] using sum_le_sum (s := univ) (fun j _ => b j)
  left
  have b : ∀ j, val v i (A j) ≤ u v A i := by
    intro j
    apply sum_le_sum_of_subset_of_nonneg
    · intro g hg
      exact by_contra fun hgi => hx ⟨g,mem_sdiff.mpr ⟨ha.1 j hg,hgi⟩⟩
    · exact fun g _ _ => hn i g
  simpa [val, ha.sum (v i)] using sum_le_sum (s := univ) (fun j _ => b j)

def give (A : Alloc I G) (i : I) (g : G) : Alloc I G :=
  fun j => if j = i then insert g (A j) else A j

theorem Valid.give (ha : Valid S A) {g : G} (hg : g ∉ S) (i : I) :
    Valid (insert g S) (FD.give A i g) := by
  constructor
  · intro j
    unfold FD.give
    split
    · exact insert_subset_insert _ (ha.1 j)
    exact (ha.1 j).trans (subset_insert _ _)
  intro x hx
  rcases mem_insert.mp hx with rfl|hs
  · refine ⟨i, by simp [FD.give], ?_⟩
    intro j hj
    by_contra ne
    exact hg (ha.1 j (by simpa [FD.give,ne] using hj))
  have ne : x ≠ g := fun e => hg (e ▸ hs)
  have eq : ∀ j, x ∈ FD.give A i g j ↔ x ∈ A j := by
    intro j
    unfold FD.give
    split <;> simp [ne]
  simp_rw [eq]
  exact ha.2 x hs

theorem valid_empty : Valid (∅ : Finset G) (fun _ : I => ∅) := by simp [Valid]

theorem valid_exists [Nonempty I] (S : Finset G) : ∃ A : Alloc I G, Valid S A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,valid_empty⟩
  | @insert g S hg ih =>
    obtain ⟨A,ha⟩ := ih
    exact ⟨_,ha.give hg (Classical.arbitrary I)⟩
end FD
