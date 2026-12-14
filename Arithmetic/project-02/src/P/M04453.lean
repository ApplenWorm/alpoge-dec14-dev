import P.M36065
import P.M54676

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

namespace w916601

variable {L : Type} [Field L] (S : w753444 L) (T : Set S.ι)

theorem w206107 (β : S.w931005) : (S.w224517 (S.w278090 β)).1 = (S.w224517 β).1 := by
  unfold w753444.w278090
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem w171717 (β : S.w931005) : S.w278090 β = β ∨ S.w278090 β ∈ S.v259673 := by
  unfold w753444.w278090
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem w437603 {γ : S.w931005} (h : (S.w224517 γ).1 ≠ γ.1) : γ ∈ S.v259673 :=
  S.w842525.mpr fun e => h (by rw [e])

variable {S T}

theorem w986284 (hK : w784177) (hT : S.w637681 T) {η γ : S.w931005} (hη : η ∈ S.v259673) (hj : (S.w224517 η).1 ∈ T)
    (hγ : γ ∈ S.v259673) (he : (S.w224517 γ).1 = (S.w224517 η).1) : γ = η ∨ γ = S.w278090 η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have w860464 : S.val (S.w224517 η).1 ≤ 1 := by omega
    unfold w753444.val at w860464
    exact S.w818513 (Finset.card_le_one.mp w860464 _ (Finset.mem_filter.mpr ⟨S.w093545.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.w093545.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.w224517 γ) (S.w093545.mpr hγ)).mp he with h | h
    · exact Or.inl (S.w818513 h)
    · exact Or.inr (S.w818513 h)

theorem w505798 (hT : S.w637681 T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.v259673, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold w753444.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem w211958 (hT : S.w637681 T) {η : S.w931005} (hη : η.1 ∉ T) (hj : (S.w224517 η).1 ∈ T) :
    (S.w278090 η).1 ∉ T := by
  rcases w171717 S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.w560302 (S.w224517 (S.w278090 η)) (S.w093545.mpr h) (by rw [w206107]; exact hj)
    rw [S.w460929] at this
    exact this hf

theorem w160476 (hT : S.w637681 T) {η : S.w931005} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold w753444.next
  split_ifs with hj
  · exact w211958 hT hη hj
  · exact hj

theorem w360343 {η : S.w931005} (hη : η.1 ∉ T) (hj : (S.w224517 η).1 ∈ T) : η ∈ S.v259673 :=
  w437603 S fun e => hη (by rw [← e]; exact hj)

theorem w001166 {η : S.w931005} (hj : (S.w224517 η).1 ∈ T) : S.next T η = S.w278090 η := by
  unfold w753444.next; rw [if_pos hj]

theorem w089558 {η : S.w931005} (hj : (S.w224517 η).1 ∉ T) : S.next T η = S.w224517 η := by
  unfold w753444.next; rw [if_neg hj]

theorem w221122 (hK : w784177) (hT : S.w637681 T) {η : S.w931005} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.w224517 η).1 ∈ T
  · have h2 : (S.w224517 (S.w278090 η)).1 ∈ T := by rw [w206107]; exact hj
    rw [w001166 hj, w001166 h2]
    rcases w171717 S η with h | h
    · rw [h, h]
    · rcases w986284 hK hT h h2 (w360343             hη hj) (w206107 S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [w089558 hj, w089558 (by rw [S.w460929]; exact hη), S.w460929]

def w368210 {γ : S.w931005} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, w877358 L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem w982521 : Function.Injective (S.w341588 T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [w753444.w341588, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def w134980 (hT : S.w637681 T) (β : Σ i : {i // i ∉ T}, w877358 L (S.K i.1)) : Σ i : {i // i ∉ T}, w877358 L (S.K i.1) :=
  w368210 (w160476 hT (η := S.w341588 T β) β.1.2)

def v809484 (hK : w784177) (hT : S.w637681 T) : S.w637976 T where
  w224517 := w134980 hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := w505798 hT hi
      exact ⟨⟨_, hT.w560302 γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  w460929 β := by
    apply w982521
    exact w221122 hK hT (η := S.w341588 T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.w341588 T) (Set.injOn_of_injective w982521)
      S.v259673.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.w224517 (S.w341588 T β) = S.w341588 T β := S.w104225.mp hn
    apply w982521
    show S.next T (S.w341588 T β) = S.w341588 T β
    rw [w089558 (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have w573381 : (S.next T (S.w341588 T β)).1 = (S.w341588 T β).1 := congrArg Subtype.val hc
    have w713276 : S.next T (S.w341588 T β) ≠ S.w341588 T β := fun e => h (w982521 e)
    by_cases hj : (S.w224517 (S.w341588 T β)).1 ∈ T
    · rw [w001166 hj] at w573381 w713276
      exact hT.w076362 _ (w360343 (η := S.w341588 T β) β.1.2 hj) hj w713276 w573381
    · rw [w089558 hj] at w573381 w713276
      exact S.other _ w713276 w573381
  spec _ := rfl

theorem w165232 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : w289150 Ω F S) (i : S.ι) (x : w877358 Ω F) :
    M.v895175 i x ↔ (M.sp x).1 = i ∨ (S.w224517 (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.w460929]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.w224517 (M.sp x), h, Or.inr (S.w460929 _).symm⟩

theorem v233583 (hK : w784177) (hT : S.w637681 T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : w289150 Ω F S) (x : w877358 Ω F) : ∃ s : S.w931005, s.1 ∉ T ∧ ∀ η : S.w931005, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.w224517 η).1 ∈ T then M.v895175 (S.w224517 η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, w522544⟩ := w505798 hT h0
    have w903400 : δ.1 ∈ T := by rw [w522544]; exact h0
    refine ⟨S.w224517 δ, hT.w560302 δ hδ w903400, fun η hη => ?_⟩
    by_cases hj : (S.w224517 η).1 ∈ T
    · rw [if_pos hj, w165232, w001166 hj]
      constructor
      · rintro (h | h)
        · left; rw [← w522544, ← h, S.w460929]
        · left; rw [← w522544, ← w206107 S η, ← h, S.w460929]
      · intro h
        have hd : (S.w224517 (S.w224517 δ)).1 = (S.w224517 η).1 := by
          rw [S.w460929, w522544]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.v259673
            · have : (S.w224517 (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.w560302 _ hm h0)
            · rw [S.w104225.mp hm] at h; exact h
        exact w986284 hK hT (w360343 hη hj) hj (S.w093545.mpr hδ) hd
    · rw [if_neg hj, w089558 hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.w224517 η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.w460929]; exact w903400) hj
        · exact absurd (by rw [← S.w818513 h]; exact w903400) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.w224517 η).1 ∈ T
    · rw [if_pos hj, w165232, w001166 hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, w206107]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact w986284 hK hT (w360343 hη hj) hj (w360343 h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, w089558 hj]
      exact Iff.rfl

end w916601

open w916601 in
theorem w232723 : w112268 := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨v809484 hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := w505798 hT hi
    exact ⟨w368210 (γ := S.w224517 γ) (hT.w560302 γ hγ hi), by show (S.w224517 (S.w224517 γ)).1 = γ.1; rw [S.w460929]⟩
  · have h := fun x => v233583 hK hT M x
    choose s hs w428549 using h
    refine ⟨fun x => w368210 (hs x), fun p β x => ?_⟩
    show w368210 (hs x) = β ∨ w368210 (hs x) = w134980 hT β ↔ _
    rw [← w428549 x (S.w341588 T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.w341588 T) h
      · right; exact congrArg (S.w341588 T) h
    · rintro (h | h)
      · left; exact w982521 h
      · right; exact w982521 h

end w439130.w902588.w281130
