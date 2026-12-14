module
public import P.M08269
public import P.M69962
public import P.M91420
public import P.M97741
public import P.M52619
public import P.M28447
public import P.M12893
public import P.M30624
public import P.M38869
public import P.M40898
public import P.M90664
public import P.M95328
public import P.M05379

@[expose] public section

namespace w439130.w611278.w451509

open MvPolynomial v160468

def w301882 (s p₁ b : ℕ) : ℕ → ℕ := fun _ => w918905 p₁ b s

theorem w258537 :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => w301882 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  w169053.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem w965902 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => w301882 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  w258537.to_comp

theorem w237330 {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.w880395 (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem w579205 : w416957 :=
  w549507 w040421 w428220

theorem w632047 : w902151 := w506864 w269273

theorem w885743 : w568376 := w412010 w647362

theorem w253802 : w466132 w484341 :=
  w856844 w119060 w663689 w579205 w632047
    w885743

theorem w280081 : w063618 w918905 :=
  w794931 w253802

theorem w439115 : w925842 w484341 :=
  w473638 w579205 w632047 w885743

theorem w211122 (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.w711445 g e b p₁) : 𝒞.w276765 g e b (w301882 s p₁ b) :=
  w253802 𝒞 g e b b p₁ (s * s) hg hA
    (w237330 hη hq) le_rfl (.inl rfl)

theorem w955922 {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.w711445 g (g * w277345 g - 2) b p₁) (hc : 𝒞.w880395 c)
    (hb : b ≤ b') : 𝒞.w276765 g (g * w277345 g - 2) b' fun _ => w484341 p₁ b' c :=
  w253802 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (w832374 hg)))

theorem w519788 {𝒞 : Cone} (E : 𝒞.w050231)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (w577065 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.v439092.w711445 g (g * w277345 g - 2) b p₁) (hs : 𝒞.w016848 s)
    (hb : b ≤ b') :
    𝒞.w276765 g (g * w277345 g - 2) b' fun _ => w918905 (max p₁ N) b' s := by
  refine w935150 (fun _ => ?_) (w865755 E hN w577065 hΔ
    (w955922 hg hA
      (w455190 E (w295052 hs)) hb))
  unfold w918905 w484341
  omega

end w439130.w611278.w451509
