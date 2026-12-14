module
public import P.M10391
public import P.M84285
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.v447140

theorem w938818 (n d t : ℕ) : n ≤ w581183 n d t ∧ 3 ≤ w581183 n d t ∧ 4 * (d + 2) ≤ w581183 n d t := by
  unfold w581183 w210011
  generalize w858573 (2 * (n - 1)) (w886195 n d t) = a
  generalize w356611 n d t = b
  generalize w886195 n d t = c
  omega

theorem w684443 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : w123670 d (κ + β) 0 C F) :
    w123670 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem w150521 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : w123670 d κ β' C F) : w123670 d κ β C F := by
  intro x y hxy hm hH
  have hL := w115591 F
  have h0 : 0 ≤ Real.log (w696871 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem w160844 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      v285448 (Fin 3) Unit (Fin 2) n 2 (w581183 n d t) (J₀ n (w581183 n d t)) (Q n (w581183 n d t)))
    (hP : w690265 adm) (hL : w155979) (hS : w231272) :
    w110591 adm fun n d t => w836684 (w283155 (J₀ n (w581183 n d t)) (Q n (w581183 n d t)) (w581183 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact w684443 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem w546534 {B : ℕ → ℕ} (hB : w109773 B) (n d t : ℕ) (hn : 2 ≤ n) :
    v285448 (Fin 3) Unit (Fin 2) n 2 (w581183 n d t) (B (w581183 n d t)) (B (w581183 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (w581183 n d t)
    (by rw [Fintype.card_fin]; exact (w938818 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (w938818 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (w938818 n d t).2.1; omega)
    (by omega) (w938818 n d t).1 (by have := (w938818 n d t).2.1; omega)

theorem w856459 {C : ℕ → ℕ → ℕ → ℕ} (h : w179026 C) : w108769 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ w444944 F hF =>
    w150521 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem w153714 {C : ℕ → ℕ → ℕ} (h : w006371 C) : w483595 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem w824221 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, v285448 (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem w608397 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      v285448 (Fin 3) Unit (Fin 2) n 2 (w581183 n d t) (J₀ n (w581183 n d t)) (Q n (w581183 n d t)) := by
  choose! J₀ Q w417636 using w824221 hM hC
  exact ⟨J₀, Q, fun n d t hn _ => w417636 n _ (by omega) (w938818 n d t).1 (w938818 n d t).2.1⟩

theorem w527050 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (w528673 : w690265 w433496)
    (hL : w155979) (hS : w231272) (hR : w829334) : w483595 := by
  obtain ⟨J₀, Q, hk⟩ := w608397 hM hC
  exact w153714 (hR _ (w160844 hk w528673 hL hS))

theorem w026009 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hP : w576437) (hL : w155979)
    (hS : w231272) : w108769 := by
  obtain ⟨J₀, Q, hk⟩ := w608397 hM hC
  exact w856459 (w160844 hk hP hL hS)

theorem w881261 {B : ℕ → ℕ} (hB : w109773 B) (hP : w576437) (hL : w155979) (hS : w231272) :
    w179026 (w538339 B) :=
  w160844 (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => w546534 hB n d t hn)
    hP hL hS

theorem w079814 {B : ℕ → ℕ} (hB : w109773 B) (w528673 : w690265 w433496) (hL : w155979)
    (hS : w231272) (hR : w829334) : w006371 (w246411 (w538339 B)) :=
  hR _ (w160844 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => w546534 hB n d t hn) w528673 hL hS)

def w599707 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => w538339 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => w246411 (w538339 B) a.1 a.2)

theorem w270207 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B) (hc : w599707)
    (w528673 : w690265 w433496) (hL : w155979) (hS : w231272) (hR : w829334) : w043546 :=
  ⟨_, (hc B w010438).2, w079814 hB w528673 hL hS hR⟩

theorem w773194 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B) (hc : w599707) (hP : w576437)
    (hL : w155979) (hS : w231272) : w093181 :=
  ⟨_, (hc B w010438).1, w881261 hB hP hL hS⟩

end w439130.v447140
