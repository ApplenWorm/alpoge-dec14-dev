module

public import P.M51426
public import P.M96439

@[expose] public section

noncomputable section

namespace w920300.w196431.w512590

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w469682 {h : v166225 L} {p : v921748 L} (s : v750023 h p) (J₀ : Finset v642603)
    (hs : ∀ z ∈ s.w846178, w964890 J₀ z) {I₀ J : Finset v642603} (hIJ : Disjoint I₀ J) :
    ∃ σ : w354531 v642603, (h.w167406 p).w640331 σ s.v749107 = s.v749107 ∧
      (∀ x : h.W.M.F, w964890 I₀ x → σ • (w590413 h.toExt).φ x = (w590413 h.toExt).φ x) ∧
      ∃ w196975 : Finset v642603, w518530 w196975 ∧ Disjoint w196975 J₀ ∧
        ∀ x : h.W.M.F, w964890 J x → w964890 w196975 (σ • (w590413 h.toExt).φ x) := by
  classical
  let w282482 : h.W.M.F → Finset v642603 := fun z => if hz : z ∈ s.w846178 then (s.w278090 z hz).choose else ∅
  have w283636 : ∀ z ∈ s.w846178, w518530 (w282482 z) ∧ w964890 (w282482 z) z := fun z hz => by
    simp only [w282482, dif_pos hz]
    exact (s.w278090 z hz).choose_spec
  let D : Finset v642603 := J.image (v642603.v602423 0)
  let A : Finset v642603 := J₀ ∪ (I₀ ∪ J).image (v642603.v602423 0) ∪ s.w846178.toFinset.biUnion w282482
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, v642603.v602423 c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := w121858 D hc
  have w994600 : Renaming σ.1 (D ∪ D.image (v642603.v602423 c)) := (w617952.renaming hσ).1
  have w817069 : Disjoint (D.image (v642603.v602423 c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset v642603, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (v642603.v602423 c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (w817069.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.w846178, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := w283636 z hz
    refine hL σ _ w994600 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn w446003
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 w446003
      exact hF _ hn m rfl
  have w424023 : ∀ (l : List h.W.M.F) (n : (h.w683382 p).T.tow738040.X), (∀ z ∈ l, σ • z = z) →
      (h.w167406 p).w640331 σ n = n →
        (h.w167406 p).w640331 σ (l.foldl (w617739 (h.w683382 p)) n) = l.foldl (w617739 (h.w683382 p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [w750911 (h.w683382 p) (h.w167406 p) ⟨h.W.act, h.W.w610832⟩ (h.w774904 p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, w424023 s.w846178 v887503.o hz ((h.w167406 p).w823544 σ), ?_, D.image (v642603.v602423 c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := w166595 (hd := w203095 h.toExt) hx
    refine hl σ _ w994600 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn w446003
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 w446003
      obtain rfl := (v642603.w613597 he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (v642603.w613597 he).1.symm
  · exact w817069.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := w166595 (hd := w203095 h.toExt) hx
    have h2 := w964890.w800454 (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end w920300.w196431.w512590
