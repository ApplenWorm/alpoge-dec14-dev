module
public import P.M17961

public section

universe u

namespace w439130.w611278.v100749

open w768258

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem w272474 {f g : w529999 ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem w496534.v121055 {n : ℕ} {c d : Finset ι → κ → w529999 ι B}
    (hc : w496534 n c) (hd : w496534 n d) : w496534 n (c - d) where
  card_eq J w513829 := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have w579870 : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact w513829 (by simp [hc0, w579870])
  w658189 J l a ha :=
    (w272474 ha).elim (hc.w658189 J l a) (hd.w658189 J l a)

private theorem w614657.v121055 [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → w529999 ι B} (hc : w614657 μ c)
    (hd : w614657 μ d) : w614657 μ (c - d) := fun J l a ha =>
  (w272474 ha).elim (hc J l a) (hd J l a)

private theorem w800374 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    w103277 (c - d) = w103277 c - w103277 d := by
  funext J
  simp [w103277, smul_sub, Finset.sum_sub_distrib]

theorem w247478 : w982804.{u} := by
  intro w223204 hdiff hact hcomm hlift hloc w886878 ι B _ _ _ _ C q n m d₀ hn hex w424931 c e hc hch he
    hce
  obtain ⟨e₁, he₁, w848016, w426003⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.v387757 q m) c).2 hch)
  have w717984 := hdiff ι B _ (n + 1) (C.v387757 (q + 1) m) e₁
  obtain ⟨u, hu, w633118, w219420⟩ : ∃ u, w496534 (n + 2) u ∧
      w614657 (C.v387757 (q + 2) m) u ∧ C.w617093 (q + 1) u = w103277 e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (w717984.1 he₁) (w717984.2 w848016) ?_
      rw [(hcomm ι B C q).1, w426003, ← hce, w223204]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra w513829
      have := (w717984.1 he₁).card_eq J (Ne.symm (by simpa [w617093] using w513829))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', w135539, -, -, w492239⟩ := w424931 e₁ u he₁ w848016 hu w219420.symm
  have w758933 : w103277 (c - C.w617093 q b') = 0 := by
    rw [w800374, ← (hcomm ι B C q).1, hce, ← w426003, w492239, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, w514821, hbc⟩ := w886878 ι B _ n (C.v387757 q m) _
    (hc.v121055 ((hact ι B C q n m b').1 hb')) (hch.v121055 ((hact ι B C q n m b').2 w135539)) w758933
    (fun h => by omega)
  exact ⟨b, b', hb, w514821, hb', w135539, by rw [hbc, sub_add_cancel]⟩

end w439130.w611278.v100749
