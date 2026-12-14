module
public import P.M62118
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial v160468

theorem w334046 (𝒞 : Cone) (g e b : ℕ) :
    𝒞.w010200 g e b ↔ ∃ p₁, 𝒞.w711445 g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem w322729 {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.w711445 g e b p₁) : 𝒞.w711445 g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem w935150 {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.w276765 g e b p₁) : 𝒞.w276765 g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem w977597 {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.w880395 c) :
    𝒞.w880395 c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem w640267 (𝒞 : Cone) : ∃ c, 𝒞.w880395 c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem w295052 {𝒞 : Cone} {s : ℕ} (h : 𝒞.w016848 s) :
    𝒞.w880395 (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem w399715 {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    w484341 p₁ b c ≤ w484341 p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem w300535 : Primrec fun x : ℕ × ℕ × ℕ => w484341 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem w231034 : Computable fun x : ℕ × ℕ × ℕ => w484341 x.1 x.2.1 x.2.2 :=
  w300535.to_comp

theorem w169053 :
    Primrec fun x : ℕ × ℕ × ℕ => w918905 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem w800689 :
    Computable fun x : ℕ × ℕ × ℕ => w918905 x.1 x.2.1 x.2.2 :=
  w169053.to_comp

theorem w832374 {g : ℕ} (hg : 0 < g) : g < g * w277345 g - 2 := by
  have h : 5 ≤ w277345 g := by
    unfold w277345
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem w330133 (w418967 : w416957) (hoff : w902151)
    (w203956 : w568376) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.w880395 c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.w884527 (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (w910240 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → v129527 k 𝒞.depth}
    (hP : 𝒞.w894104 x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → v129527 k 𝒞.depth, 𝒞.w894104 x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → v129527 k 𝒞.depth, 𝒞.w894104 x g (p * e + b') Q := by
    rcases w910240 with rfl | w910240
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine w910240.imp (fun h0 hdvd => ?_) fun w112245 => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left w112245 (Fact.out : p.Prime).pos
        omega
    have h := w203956 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.w991492 f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', w795580⟩ := w418967 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (w795580 f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem w856844 (w998640 : w457625) (w979145 : w766978)
    (w418967 : w416957) (hoff : w902151) (w203956 : w568376) :
    w466132 w484341 := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, w432456, hq, w403134, hA⟩ hc hb w910240 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := w998640 𝒞
  obtain ⟨hsep, w737373⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := w979145 𝒞 p _ root q g (p * e + b) c₀ w432456 hq w403134 hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := w737373 ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, w795580⟩ := w330133 w418967 hoff w203956 hc hx hb w910240
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, w795580 f, h.w991492 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem w794931 (h : w466132 w484341) :
    w063618 w918905 :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (w295052 hs)

theorem w473638 (w418967 : w416957) (hoff : w902151)
    (w203956 : w568376) : w925842 w484341 := by
  intro 𝒞 g e b b' c p₁ hS hc hb w910240 d p _ hp x hx
  obtain ⟨P, w795580, w713276, w451795⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, w795580⟩ := w330133 w418967 hoff w203956 hc hx hb w910240
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (w795580 f).1, fun f => (w795580 f).2.2, w713276,
      fun S _ _ y hy => (w451795 S y hy).1, fun S _ _ y hy => (w451795 S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, w795580 f, h.w991492 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end w439130.w611278.w451509
