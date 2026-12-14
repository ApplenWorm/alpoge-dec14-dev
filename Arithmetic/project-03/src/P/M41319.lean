module
public import P.M77217
public import P.M84285
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.v447140

theorem w302071 (n d t : ℕ) :
    n ≤ w117626 n d t ∧ 3 ≤ w117626 n d t ∧ 2 * w298934 n d t ^ 2 + 7 ≤ w117626 n d t := by
  have h : n ≤ w581183 n d t := by
    unfold w581183 w210011
    generalize w858573 (2 * (n - 1)) (w886195 n d t) = a
    generalize w356611 n d t = b
    generalize w886195 n d t = c
    omega
  unfold w117626
  generalize w298934 n d t ^ 2 = a
  generalize w581183 n d t = b at h ⊢
  generalize (d + 2 * w772693 d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem w506586 (n d t : ℕ) :
    Fintype.card (w502142 (w298934 n d t ^ 2 + 1)) ≤ w117626 n d t ∧
      Fintype.card (w689035 (w298934 n d t ^ 2 + 1)) ≤ w117626 n d t ∧
      Fintype.card (w688348 (w298934 n d t ^ 2 + 1)) ≤ w117626 n d t := by
  have hk := (w302071 n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize w298934 n d t ^ 2 = a at hk ⊢
  omega

theorem w667450 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : w285561 n d κ β' C F) : w285561 n d κ β C F := by
  intro x y hxy hm hH
  have hL := w115591 F
  have h0 : 0 ≤ Real.log (w696871 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem w540831 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : w235207 n d κ β' C F) : w235207 n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := w115591 F
  have h0 : 0 ≤ Real.log (w696871 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem w036290 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : w376432 n d κ β' C F) : w376432 n d κ β C F := by
  intro S hS x y hxy hm w898539
  rcases h S hS x y hxy hm w898539 with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (w859874 F)) ≤ Real.log (w696871 x y)
    · have hL := w115591 F
      have h0 : 0 ≤ Real.log (w696871 x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem w997174 {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : w285561 n d κ β C F := by
  intro x y _ _ hH
  have hL := w115591 F
  have h0 : 0 < Real.log (w696871 x y) := by nlinarith
  have hN : 0 ≤ w372658 (n - 1) (w206100 F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem w353777 {C : ℕ → ℕ → ℕ → ℕ} (h : w213947 C) : w095581 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => w667450 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem w847144 {C : ℕ → ℕ → ℕ → ℕ} (h : w178029 C) : w964749 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => w540831 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem w265008 {C : ℕ → ℕ → ℕ → ℕ} (h : w093200 C) : w998432 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => w036290 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem w657693 {C : ℕ → ℕ → ℕ} (h : w066673 C) : w708558 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem w358798 {C : ℕ → ℕ} (h : w781762 C) : w023513 := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem w851469 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      v285448 (w502142 (w298934 n d t ^ 2 + 1)) (w689035 (w298934 n d t ^ 2 + 1)) (w688348 (w298934 n d t ^ 2 + 1))
        n 2 (w117626 n d t) (J₀ n d t) (Q n d t))
    (hP : w828922 adm) (hL : w297435) (hS : w584951) :
    w999191 adm fun n d t => w836684 (w283155 (J₀ n d t) (Q n d t) (w117626 n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact w997174 (by unfold w836684; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem w521879 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, v285448 (w502142 (w298934 n d t ^ 2 + 1)) (w689035 (w298934 n d t ^ 2 + 1))
      (w688348 (w298934 n d t ^ 2 + 1)) n 2 (w117626 n d t) J₀ Q := by
  have hk := w302071 n d t
  have hc := w506586 n d t
  obtain ⟨𝒯, hT, h⟩ := hC (w502142 _) (w689035 _) (w688348 _) n 2 (w117626 n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem w639077 {adm w004400 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, w004400 n d κ → adm n d κ)
    (h : w999191 adm C) : w999191 w004400 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem w405308 {adm w004400 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, w004400 n d κ → adm n d κ)
    (h : w001968 adm C) : w001968 w004400 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem w316816 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hP : w351741) (hL : w297435)
    (hS : w584951) (hCS : w966372) (w171548 : w791917) (hR : w732108) (hA : w488267) (hK : w780902) :
    w095581 ∧ w964749 ∧ w998432 ∧ w708558 ∧ w023513 := by
  choose! J₀ Q w417636 using w521879 hM hC
  have h := w851469 (J₀ := J₀) (Q := Q) (fun n d t hn _ => w417636 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨w353777 h, w847144 hs, w265008 (w171548 _ _ hs), w657693 (hR _ (w405308 hK hs)),
    w358798 (hA _ (w639077 hK h))⟩

theorem w784509 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hP : w828922 w975574)
    (hL : w297435) (hS : w584951) (hCS : w966372) (w171548 : w791917) (hR : w732108) (hA : w488267) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, w999191 w975574 C ∧ w001968 w975574 C ∧ w209558 w975574 C) ∧
      w708558 ∧ w023513 := by
  choose! J₀ Q w417636 using w521879 hM hC
  have h := w851469 (J₀ := J₀) (Q := Q) (fun n d t hn _ => w417636 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, w171548 _ _ hs⟩, w657693 (hR _ hs), w358798 (hA _ h)⟩

theorem w128601 {B : ℕ → ℕ} (hB : w109773 B) (hP : w351741) (hL : w297435)
    (hS : w584951) (hCS : w966372) (w171548 : w791917) (hR : w732108) (hA : w488267) (hK : w780902) :
    w213947 (w617737 B) ∧ w178029 (w617737 B) ∧ w093200 (w617737 B) ∧ w066673 (w591566 (w617737 B)) ∧
      w781762 (w830069 (w617737 B)) := by
  have h : w213947 (w617737 B) := w851469 (J₀ := fun n d t => B (w117626 n d t))
    (Q := fun n d t => B (w117626 n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (w117626 n d t) (w506586 n d t).1 (w506586 n d t).2.1
      (w506586 n d t).2.2 (by omega) (w302071 n d t).1 (by have := (w302071 n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, w171548 _ _ hs, hR _ (w405308 hK hs), hA _ (w639077 hK h)⟩

theorem w474474 {B : ℕ → ℕ} (hB : w109773 B) (n d t : ℕ) (hn : 2 ≤ n) :
    v285448 (w502142 (w298934 n d t ^ 2 + 1)) (w689035 (w298934 n d t ^ 2 + 1)) (w688348 (w298934 n d t ^ 2 + 1))
      n 2 (w117626 n d t) (B (w117626 n d t)) (B (w117626 n d t)) :=
  hB _ _ _ n 2 (w117626 n d t) (w506586 n d t).1 (w506586 n d t).2.1 (w506586 n d t).2.2
    (by omega) (w302071 n d t).1 (by have := (w302071 n d t).2.1; omega)

theorem w351548 {B : ℕ → ℕ} (hB : w109773 B) (hP : w828922 w975574) (hL : w297435)
    (hS : w584951) (hCS : w966372) (w171548 : w791917) (hR : w732108) (hA : w488267) :
    w999191 w975574 (w617737 B) ∧ w001968 w975574 (w617737 B) ∧ w209558 w975574 (w617737 B) ∧
      w066673 (w591566 (w617737 B)) ∧ w781762 (w830069 (w617737 B)) := by
  have h : w999191 w975574 (w617737 B) := w851469 (J₀ := fun n d t => B (w117626 n d t))
    (Q := fun n d t => B (w117626 n d t)) (fun n d t hn _ => w474474 hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, w171548 _ _ hs, hR _ hs, hA _ h⟩

def w916111 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => w617737 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => w591566 (w617737 B) a.1 a.2)

theorem w884933 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B) (hc : w916111)
    (hP : w351741) (hL : w297435) (hS : w584951) (hCS : w966372) (w171548 : w791917)
    (hR : w732108) (hA : w488267) (hK : w780902) : w900647 ∧ w452547 ∧ w671083 := by
  obtain ⟨h1, -, h3, h4, -⟩ := w128601 hB hP hL hS hCS w171548 hR hA hK
  exact ⟨⟨_, (hc B w010438).1, h1⟩, ⟨_, (hc B w010438).1, h3⟩, ⟨_, (hc B w010438).2, h4⟩⟩

theorem w025226 {B : ℕ → ℕ} (hB : w109773 B) (hP : w828922 w975574) (hL : w297435)
    (hS : w584951) (hCS : w966372) (w171548 : w791917) (hR : w732108) (hA : w488267) (w703352 : w527992) :
    w989933 w591814 (fun d t => w617737 B (w591814 d t) d (w149115 t)) ∧
      w189940 w591814 (fun d t => w617737 B (w591814 d t) d (w149115 t)) := by
  obtain ⟨h1, h2, -⟩ := w351548 hB hP hL hS hCS w171548 hR hA
  exact w703352 _ h1 h2

theorem w111909 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B) (hc : w916111)
    (hP : w828922 w975574) (hL : w297435) (hS : w584951) (hCS : w966372) (w171548 : w791917)
    (hR : w732108) (hA : w488267) : w270316 ∧ w671083 := by
  obtain ⟨h1, -, -, h4, -⟩ := w351548 hB hP hL hS hCS w171548 hR hA
  exact ⟨⟨_, (hc B w010438).1, h1⟩, ⟨_, (hc B w010438).2, h4⟩⟩

end w439130.v447140
