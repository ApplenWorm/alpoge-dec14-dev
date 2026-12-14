import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem v483019 {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, w512847, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => w512847 hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem v802713 {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : v892529 H x ≠ 0) :
    ((v892529 H x).Splits → (v892529 G x).Splits) ∧ w715738 G x ⊆ w715738 H x := by
  have hd : v892529 G x ∣ v892529 H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold w715738 at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : w050044 → w684856 → w171972 → w570065 → w182288 → w005260 → v297605 := by
  intro w605979 w552165 c2 w548892 w421463 w886459 K L _ _ _ _ S w385834 O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨w112154, w046396, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, w713276⟩ := hD
  have w169351 := fun G : L[X][X] => w605979 L S.P.m S.P.m 0 0 G 0
  have w481299 : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (w169351 G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (w169351 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (w169351 O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have w925223 : w901615 (swap O₂) = w166291 O₂ := (w169351 O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.w078760
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨w977805, g₁₁, w164260⟩ := w886459 K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, w176717⟩ := w886459 K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, w499664⟩ := w886459 K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨w346598, g₂₂, w640349⟩ := w886459 K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := w421463 L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := w421463 L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (w548892 L S.P.m w385834 w112154 w046396).2
  obtain ⟨T₂, t₂, z₂⟩ := (w548892 L S.P.m (swap w385834) (by simpa using w112154) ((w169351 w385834).2.2.2.1.1 w046396)).2
  obtain ⟨I, hI, w552650⟩ := v483019 (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z w512847 => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (w512847 z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (w512847 z hz).2
  set Z := X₁ ∪ X₂ ∪ w977805 ∪ G₂₁ ∪ G₁₂ ∪ w346598 ∪ I with w512847
  set w227202 := Z.image Prod.snd ∪ B₂ ∪ T₂ with w166854
  have w894543 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have w951561 : w227202.card ≤ S.P.w370372 := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) w977805
    have a₃ := u (X₁ ∪ X₂ ∪ w977805) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ w977805 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ w977805 ∪ G₂₁ ∪ G₁₂) w346598
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ w977805 ∪ G₂₁ ∪ G₁₂ ∪ w346598) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : w227202.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.w370372 = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold w478944.w370372; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨w227202.biUnion (w715738 (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul w227202 (w715738 (swap O₁)) S.P.m fun y _ => (w552165 L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (w227202.biUnion (w715738 (swap O₁))) B₁
    have a₃ := card_union_le (w227202.biUnion (w715738 (swap O₁)) ∪ B₁) T₁
    have a₄ : w227202.card * S.P.m ≤ S.P.w370372 * S.P.m := Nat.mul_le_mul_right _ w951561
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.w370372 := Nat.le_add_left _ _
    have a₆ : S.P.w370372 ≤ S.P.w370372 * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.w370372 = 3 * (S.P.w370372 * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (w156664 w385834 (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := v802713 d₁ x (z₁ x hx₃)
  have w123209 : ∀ y ∈ w715738 O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((w552165 L _ _ x c₁).2.2 y).1 hy
  have w442274 : ∀ y, ∀ x' ∈ w715738 (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← w481299]; exact ((w552165 L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ w715738 O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ w227202 := fun h => hx₁ y h (((w552165 L _ _ y c₁').2.2 x).2 (by rw [w481299]; exact w123209 y hy))
    simp only [w166854, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have w319538 : ∀ y ∈ w715738 O₁ x, (w715738 (swap O₂) y).card = w166291 O₂ ∧ ∀ x' ∈ w715738 (swap O₂) y, w262278 w385834 n x' := by
    intro y hy
    obtain ⟨-, w609610, -, w793470⟩ := (w156664 w385834 n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, w979212⟩ := v802713 (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨w925223 ▸ f₂ y (off y hy).2.1 (q₃ w609610), fun x' h => w793470 x' (w979212 h)⟩
  have w288922 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨w288922, fun y hy => (w319538 y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (w715738 O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : w166291 O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (w715738 (swap O₂) y).card by rw [(w319538 y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (w552650 _ ⟨fun h => w713276 ⟨h1, h⟩, w123209 y hy, w442274 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (w715738 (swap O₂) y).card by
        have := c₂.2.1; rw [(w319538 y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [w512847, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (w123209 y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨w164260 _ (w123209 y hy) (o x).1.1.1.1.2 a b, w176717 _ (w123209 y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (w442274 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨w499664 _ (w442274 y x' hx') (o x').1.1.2 a b, w640349 _ (w442274 y x' hx') (o x').1.2 a b⟩⟩, (w319538 y hy).2 x' hx'⟩⟩

end w018216.v568754
