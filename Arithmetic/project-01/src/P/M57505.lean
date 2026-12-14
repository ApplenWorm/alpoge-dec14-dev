module
public import P.M17961

@[expose] public section

universe u

namespace w439130.w611278.v100749

open w768258

theorem w030265 (hacyc : w072169.{u}) (hdiff : w995667.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (q : ℕ) (m : ℤ)
    (w895881 : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.w063404 q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have w579418 : w103277 c = 0 := by
    funext J
    by_contra w513829
    have := ((hdiff ι B _ _ (C.v387757 q m) c).1 hc).card_eq J (by simpa using w513829)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, w514821, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.v387757 q m) c hc hhom w579418
    (fun _ l => by simp only [v387757]; linarith [w895881 l])
  refine ⟨b, 0, hb, w514821, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, w617093]

theorem w421353 (w424931 : w093761.{u}) (hacyc : w072169.{u})
    (hdiff : w995667.{u}) : w400512.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex w895881
  have key : ∀ s k, k + s = Fintype.card ι - n → C.w063404 k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact w030265 hacyc hdiff C _ m (by simpa using w895881)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact w424931 ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem w033065 {ι B : Type u} [Fintype ι] [CommRing B] (C : w768258 ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem w419668 (h : w400512.{u}) : w271629.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := w033065 C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem w833715 (h : w400512.{u}) : w437852.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := w033065 C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.v288993 φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end w439130.w611278.v100749
