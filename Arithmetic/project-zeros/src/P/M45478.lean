module

public import P.M74281
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M94311

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w214764 {v : w844553 p} {l : ℕ} (c : v608917 p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem w287567 {v v' : w844553 p} {n : ℕ} (c : v608917 p) (h : v.v341837 n v') : (c • v).v341837 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem w217485 (v : w844553 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem w402841 (digits : w327954) (zero : w411148) (cancel : w829594) (w425569 : w581356)
    (w395860 : w568932) (w764469 : w390160) (base : w632659) (move : w139229) (w208618 : w460633)
    (w627614 : w823575) (w410614 : w034603) (w184041 : w050706) (w003193 : w920868) : w054904 := by
  intro lim w784294 w249014 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', w684909 O v j y → w684909 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact w623087.v419109 _ le_rfl))
  let line : w844553 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (w684909 O v j)
  have w449207 : ∀ {v j y}, w684909 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (w684909 O v j) ⟨y, hy⟩) hy
  have w050679 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.v341837 (m + 1) v' →
      O.pt ((p : v608917 p) ^ (m + 1 - j) • v) = O.pt ((p : v608917 p) ^ (m + 1 - j) • v') := fun v v' j h0 w918091 hc =>
    w764469 lim (w395860 digits) p m Ω κ X O _ _ (w214764 _ h0) (w214764 _ w918091) (w287567 _ hc)
  let C : ℕ → Set (w844553 p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, w684909 O v j y ∧
    ∀ s : w234091 p m, w151472 s i → X.a s • y = y}
  have w420738 : ∀ i (v : w844553 p), v.v522967 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have w042989 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have w049370 : i ∈ ({0, i} : Finset ℕ) := by simp
    refine w003193 w784294 w249014 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (v642264 a j), base lim p m Ω κ X O a j (hF 0 w042989) ha hj,
        fun s hs => w627614 p m Ω κ X s i a j (hF 0 w042989) (hF i w049370) hs⟩
    · intro v v' w573381 w498977 w080318 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, w050679 v v' j (w498977 0 w042989) (w080318 0 w042989) hc]⟩, hs⟩
    · intro g v w573381 w498977 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (w498977 0 w042989) (hg 0 w042989).1 (hg 0 w042989).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, w410614 p m g s i hs' (hg 0 w042989).1 (hg i w049370).1 (hg 0 w042989).2 (hg i w049370).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v w573381 w498977 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := w573381 (w498977 0 w042989) (w498977 i w049370) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ w042989)
      have hai : a ≠ i := fun e => ha (e ▸ w049370)
      obtain ⟨y', hy', ht⟩ := w208618 lim cancel w425569 p m Ω κ X O a t v j y ha0 (w498977 0 w042989) hj hy
      exact ⟨y', hy', fun s hs' => w184041 lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.v522967 → j ≤ m + 1 → w684909 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := w420738 _ v hu h0 (w217485 v) h0 (w217485 v) j hj
    rw [w449207 hy]
    exact hy
  refine ⟨{
    tow585063 := O
    line := line
    congr := ?_
    int := ?_
    w685108 := ?_
    w237290 := ?_
    swap := ?_
    w119464 := ?_
    w391512 := ?_ }⟩
  · intro v v' j h0 w918091 hu hj hc
    have hg := good v j h0 hu hj
    exact (w449207 (y := line v j) ⟨hg.1, by rw [hg.2, w050679 v v' j h0 w918091 hc]⟩).symm
  · intro a j h0 ha hj
    exact w449207 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (w449207 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := w208618 lim cancel w425569 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [w449207 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := w420738 i v hu h0 hi h0 hi j hj
    rw [w449207 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end w920300.w296662.w565755.v084879
