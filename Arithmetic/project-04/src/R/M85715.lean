import Mathlib
import R.M25534
import R.M91027
import R.M37445
import R.M24460
import R.M65158
import R.M47355
import R.M99152

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w067216

structure w130646 {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  w830552 : Fin size → Fin L.length
  w676672 : Fin size → Fin L'.length
  w623026 : StrictMono w830552
  w172029 : StrictMono w676672
  get_eq : ∀ a : Fin size, L.get (w830552 a) = L'.get (w676672 a)
  w953244 : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, w830552 a = i
  w300117 : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, w676672 a = i

namespace w130646

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L') :
    w130646 L' L where
  size := h.size
  w830552 := h.w676672
  w676672 := h.w830552
  w623026 := h.w172029
  w172029 := h.w623026
  get_eq := fun a => (h.get_eq a).symm
  w953244 := h.w300117
  w300117 := h.w953244

def v576004 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.w830552 a ∈ J) Finset.univ

def v412612 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.w676672 (h.v576004 J)

theorem w901920 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.v576004 J ↔ h.w830552 a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem w528296 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.v412612 J ↔ ∃ a : Fin h.size, h.w676672 a = i ∧ h.w830552 a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.w901920 J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.w901920 J a).2 haJ, hai⟩

theorem v585274 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : w130646 L L') :
    h.symm.symm = h := rfl

end w130646

private def w903664 {Y : Scheme.{u}} (L : List Y.IdealSheafData) : w130646 L L where
  size := L.length
  w830552 := id
  w676672 := id
  w623026 := strictMono_id
  w172029 := strictMono_id
  get_eq := fun _ => rfl
  w953244 := fun i _ => ⟨i, rfl⟩
  w300117 := fun i _ => ⟨i, rfl⟩

private def w971279 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') : w130646 ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  w830552 := fun a => (rel.w830552 a).succ
  w676672 := rel.w676672
  w623026 := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.w623026 hab)
  w172029 := rel.w172029
  get_eq := fun a => rel.get_eq a
  w953244 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.w953244 j hj
      exact ⟨a, by rw [ha]⟩
  w300117 := rel.w300117

private def w009037 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') : w130646 L ((⊤ : Y.IdealSheafData) :: L') :=
  (w971279 rel.symm).symm

private def w764231 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : w130646 L L') : w130646 (D :: L) (D :: L') where
  size := rel.size + 1
  w830552 := Fin.cases 0 (fun b => (rel.w830552 b).succ)
  w676672 := Fin.cases 0 (fun b => (rel.w676672 b).succ)
  w623026 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.w623026 (Fin.succ_lt_succ_iff.1 hab))
  w172029 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.w172029 (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  w953244 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.w953244 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  w300117 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.w300117 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem w466140 {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      w933046.w063304 L = w933046.w063304 L' →
      Nonempty (w130646 L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨w903664 []⟩
  | succ n ih =>
      intro L L' hlen w107372
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨w903664 []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have w307929 : w933046.w063304 ([] : List Y.IdealSheafData)
                    = w933046.w063304 t' := by
                  simpa [w933046.w063304] using w107372
                obtain ⟨r⟩ := ih [] t' hlen' w307929
                exact ⟨w009037 r⟩
              · exfalso
                simp [w933046.w063304, hD'] at w107372
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have w307929 : w933046.w063304 t = w933046.w063304 L' := by
              simpa [w933046.w063304] using w107372
            obtain ⟨r⟩ := ih t L' hlen' w307929
            exact ⟨w971279 r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [w933046.w063304, hD] at w107372
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have w307929 : w933046.w063304 (D :: t)
                      = w933046.w063304 t' := by
                    simpa [w933046.w063304, hD] using w107372
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' w307929
                  exact ⟨w009037 r⟩
                · have hcons : D = D' ∧ w933046.w063304 t
                      = w933046.w063304 t' := by
                    simpa [w933046.w063304, hD, hD'] using w107372
                  obtain ⟨rfl, w307929⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' w307929
                  exact ⟨w764231 _ r⟩

theorem w424271 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') : Nonempty (w130646 L L') := by
  rw [w933046.w384787] at h
  exact w466140 (L.length + L'.length) L L' le_rfl h

theorem w977349 {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    w933046.w189128 L L :=
  w933046.w189128.v419109 L

theorem w853425 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') : w933046.w189128 L' L :=
  h.symm

theorem w852884 {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') (h' : w933046.w189128 L' L'') :
    w933046.w189128 L L'' :=
  h.trans h'

theorem w998750 {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : w933046.w189128 L₁ L₁') (h₂ : w933046.w189128 L₂ L₂') :
    w933046.w189128 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.v508423 h₂

private theorem w617548 {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.w241542
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem w926606 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    w265349 L J = ⊤ := by
  rw [w303932]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem w516670 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ v932612 L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : w265349 L J = ⊤ := w926606 L J hj hg
  have h2 : C ⊆ (↑(w265349 L J).support : Set ↥Y) := by
    simp only [v932612, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, w617548] at h2
  exact (w740098 hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem w098355 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (w214820 : w265349 L J = w265349 L' J') : v932612 L J = v932612 L' J' := by
  unfold v932612
  rw [w214820]

private theorem w794902 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (J : Finset (Fin L.length)) (w926297 : ∀ j ∈ J, L.get j ≠ ⊤) :
    w265349 L J = w265349 L' (rel.v412612 J) := by
  rw [w303932, w303932]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.w953244 j (w926297 j hj)
    have hmem : rel.w676672 a ∈ rel.v412612 J :=
      (rel.w528296 J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.w676672 a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.v412612 J) => L'.get i)
      (rel.w676672 a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.w528296 J i).1 hi
    have h1 : L'.get i = L.get (rel.w830552 a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.w830552 a) haJ

private theorem w755957 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (J : Finset (Fin L.length)) (w926297 : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.w830552 (rel.v576004 J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.w901920 J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.w953244 j (w926297 j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.w901920 J a).2 (by rw [ha]; exact hj)

private theorem w016360 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (J : Finset (Fin L.length)) (w926297 : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.v412612 J).card = J.card := by
  have h1 : (rel.v412612 J).card = (rel.v576004 J).card :=
    Finset.card_image_of_injective _ rel.w172029.injective
  have h2 : (Finset.image rel.w830552 (rel.v576004 J)).card = (rel.v576004 J).card :=
    Finset.card_image_of_injective _ rel.w623026.injective
  rw [w755957 rel J w926297] at h2
  rw [h1, ← h2]

private theorem w377942 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : w549788 I m L r J C) : w549788 I m L' r (rel.v412612 J) C := by
  unfold w549788 at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have w926297 : ∀ j ∈ J, L.get j ≠ ⊤ := w516670 hC
  refine ⟨?_, ?_, horder⟩
  · rw [w016360 rel J w926297]
    exact hcard
  · rw [← w098355 J (rel.v412612 J) (w794902 rel J w926297)]
    exact hC

private theorem w144035 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) :
    w814858 I m L = w814858 I m L' := by
  have w511025 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        w549788 I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        w549788 I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.v412612 J, C, w377942 rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.v412612 J, C, w377942 rel.symm hc⟩
  unfold w814858
  exact congrArg sInf w511025

private theorem w689431 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : w549788 I m L r J C), w477513 I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : w549788 I m L' r J C),
        w477513 I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.v412612 J)
    (le_iSup_of_le C (le_iSup_of_le (w377942 rel hc) le_rfl))

private theorem w512662 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) :
    w265872 I m L = w265872 I m L' := by
  have w159613 : w814858 I m L = w814858 I m L' := w144035 rel I m
  unfold w265872
  rw [w159613]
  exact le_antisymm (w689431 rel I m _) (w689431 rel.symm I m _)

private theorem w030182 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (w513829 : w912014 I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold w912014 at w513829
  obtain ⟨C, hc, -⟩ := w513829
  unfold w549788 at hc
  exact w516670 hc.2.1

private theorem w475411 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (w513829 : w912014 I m L J) :
    J.card = w814858 I m L := by
  unfold w912014 at w513829
  obtain ⟨C, hc, -⟩ := w513829
  unfold w549788 at hc
  exact hc.1

private theorem w650616 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (w513829 : w912014 I m L J) : w912014 I m L' (rel.v412612 J) := by
  unfold w912014 at w513829 ⊢
  obtain ⟨C, hc, w472461⟩ := w513829
  refine ⟨C, ?_, ?_⟩
  · rw [← w144035 rel I m]
    exact w377942 rel hc
  · rw [w472461]
    exact w512662 rel I m

private theorem w890267 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), w912014 I m L J) :
    w912014 I m L (w488380 I m L) ∧
      ∀ K : Finset (Fin L.length), w912014 I m L K →
        w836307 K ≤ w836307 (w488380 I m L) := by
  have w713276 : ({c : ℕ | ∃ J : Finset (Fin L.length), w912014 I m L J ∧
      w836307 J = c}).Nonempty := by
    obtain ⟨J, w513829⟩ := hex
    exact ⟨w836307 J, J, w513829, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), w912014 I m L J ∧
      w836307 J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold w836307
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : w737638 I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), w912014 I m L J ∧
      w836307 J = c} := by
    unfold w737638
    exact Nat.sSup_mem w713276 hbdd
  obtain ⟨J₀, hJ₀, w195095⟩ := hmem
  have w533127 : ∃ J : Finset (Fin L.length), w912014 I m L J ∧ w836307 J = w737638 I m L :=
    ⟨J₀, hJ₀, w195095⟩
  have hch : w488380 I m L = w533127.choose := by
    unfold w488380
    exact dif_pos w533127
  have hspec := w533127.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold w737638
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem w038779 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), w912014 I m L J) :
    w488380 I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), w912014 I m L J ∧ w836307 J = w737638 I m L := by
    rintro ⟨J, w513829, -⟩
    exact hex ⟨J, w513829⟩
  unfold w488380
  exact dif_neg hno

private theorem w043768 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (w513829 : w912014 I m L J)
    (hmax : ∀ K : Finset (Fin L.length), w912014 I m L K → w836307 K ≤ w836307 J) :
    w488380 I m L = J := by
  obtain ⟨hb, w108786⟩ := w890267 I m L ⟨J, w513829⟩
  have h1 : w836307 (w488380 I m L) = w836307 J :=
    le_antisymm (hmax _ hb) (w108786 J w513829)
  exact w549293 h1

private theorem w759844 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ w488380 I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), w912014 I m L J
  · exact w030182 I m L (w890267 I m L hex).1
  · rw [w038779 I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem w566266 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (J K : Finset (Fin L.length))
    (w513829 : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    w836307 (rel.v412612 K) < w836307 (rel.v412612 J) ↔
      w836307 K < w836307 J := by
  have w990578 : (rel.v412612 J).card = (rel.v412612 K).card := by
    rw [w016360 rel J w513829, w016360 rel K hK]
    exact hcard
  have e1 := w649483 (rel.v412612 J) (rel.v412612 K) w990578
  have e2 := w649483 J K hcard
  have htJ : rel.v412612 J = Finset.image rel.w676672 (rel.v576004 J) := rfl
  have w858620 : rel.v412612 K = Finset.image rel.w676672 (rel.v576004 K) := rfl
  have hA := w531282 rel.w676672 rel.w172029
    (rel.v576004 J) (rel.v576004 K)
  have hB := w531282 rel.w830552 rel.w623026
    (rel.v576004 J) (rel.v576004 K)
  rw [w755957 rel J w513829, w755957 rel K hK] at hB
  rw [e1, e2, htJ, w858620, hA, hB]

private theorem w192446 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.v412612 (rel.symm.v412612 K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.w528296 _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (w130646.w528296 rel.symm K (rel.w830552 a)).1 haK
    have hba : b = a := rel.w623026.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.w300117 i (hK i hi)
    refine (rel.w528296 _ i).2 ⟨a, ha, ?_⟩
    refine (w130646.w528296 rel.symm K (rel.w830552 a)).2 ⟨a, rfl, ?_⟩
    show rel.w676672 a ∈ K
    rw [ha]
    exact hi

private theorem w157769 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) :
    w488380 I m L' = rel.v412612 (w488380 I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), w912014 I m L J
  · obtain ⟨w113067, w108786⟩ := w890267 I m L hex
    refine w043768 I m L' (w650616 rel I m w113067) ?_
    intro K hK
    have hK0 : w912014 I m L (rel.symm.v412612 K) := w650616 rel.symm I m hK
    have w000213 : rel.v412612 (rel.symm.v412612 K) = K :=
      w192446 rel K (w030182 I m L' hK)
    have hcard : (rel.symm.v412612 K).card = (w488380 I m L).card := by
      rw [w475411 I m L hK0, w475411 I m L w113067]
    have hlt := w566266 rel (rel.symm.v412612 K) (w488380 I m L)
      (w030182 I m L hK0) (w030182 I m L w113067) hcard
    have hnot : ¬ (w836307 (w488380 I m L) < w836307 (rel.symm.v412612 K)) :=
      not_lt.2 (w108786 _ hK0)
    have w685780 : ¬ (w836307 (rel.v412612 (w488380 I m L)) <
        w836307 (rel.v412612 (rel.symm.v412612 K))) := fun hc => hnot (hlt.1 hc)
    rw [w000213] at w685780
    exact not_lt.1 w685780
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), w912014 I m L' J := by
      rintro ⟨J, w513829⟩
      exact hex ⟨rel.symm.v412612 J, w650616 rel.symm I m w513829⟩
    rw [w038779 I m L' hex', w038779 I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.w528296 _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem w185298 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) :
    w970183 I m L = w970183 I m L' := by
  have w159613 := w144035 rel I m
  have hmax := w512662 rel I m
  have hch := w157769 rel I m
  have w926297 := w759844 I m L
  have w266882 : rel.symm.v412612 (rel.v412612 (w488380 I m L)) = w488380 I m L :=
    w192446 rel.symm (w488380 I m L) w926297
  have w511025 : {C : Set ↥Y | w549788 I m L (w814858 I m L) (w488380 I m L) C ∧
        w477513 I C = w265872 I m L}
      = {C : Set ↥Y | w549788 I m L' (w814858 I m L') (w488380 I m L') C ∧
        w477513 I C = w265872 I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← w159613, ← hmax]
    constructor
    · rintro ⟨hc, w472461⟩
      exact ⟨w377942 rel hc, w472461⟩
    · rintro ⟨hc, w472461⟩
      refine ⟨?_, w472461⟩
      have h2 := w377942 rel.symm hc
      rwa [w266882] at h2
  unfold w970183
  exact congrArg Set.sUnion w511025

private theorem w881612 {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    w666864 M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = w666864 M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem w147770 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : w130646 L L') (I : Y.IdealSheafData) (m : ℕ) :
    w842287 I m L = w842287 I m L' := by
  have w159613 := w144035 rel I m
  have w362383 := w185298 rel I m
  have hint : w265349 L (w488380 I m L) = w265349 L' (w488380 I m L') := by
    rw [w157769 rel I m]
    exact w794902 rel (w488380 I m L) (w759844 I m L)
  have hiff : (w814858 I m L ≠ 0 ∧
        IsOpen (⇑(w265349 L (w488380 I m L)).subschemeι ⁻¹' w970183 I m L))
      ↔ (w814858 I m L' ≠ 0 ∧
        IsOpen (⇑(w265349 L' (w488380 I m L')).subschemeι ⁻¹' w970183 I m L')) := by
    rw [w159613, hint, w362383]
  unfold w842287
  by_cases hc : w814858 I m L ≠ 0 ∧
      IsOpen (⇑(w265349 L (w488380 I m L)).subschemeι ⁻¹' w970183 I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact w881612 hint w362383 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem w663688 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : w933046.w189128 L L') :
    w814858 I m L = w814858 I m L' := by
  obtain ⟨rel⟩ := w424271 h
  exact w144035 rel I m

theorem w522582 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : w933046.w189128 L L') :
    w265872 I m L = w265872 I m L' := by
  obtain ⟨rel⟩ := w424271 h
  exact w512662 rel I m

theorem w894218 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : w933046.w189128 L L') :
    w970183 I m L = w970183 I m L' := by
  obtain ⟨rel⟩ := w424271 h
  exact w185298 rel I m

theorem w106817 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : w933046.w189128 L L') :
    w842287 I m L = w842287 I m L' := by
  obtain ⟨rel⟩ := w424271 h
  exact w147770 rel I m

theorem w060794 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : w933046.w189128 L L')
    (w901532 : {J : Finset (Fin L.length) | w912014 I m L J}.Finite) :
    w842287 I m L = w842287 I m L' :=
  w106817 I m h

end w067216

end w947660
