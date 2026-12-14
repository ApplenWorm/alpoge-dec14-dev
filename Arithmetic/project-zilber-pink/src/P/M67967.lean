module
public import P.M09459
public import P.M06258
public import P.M92642
public import P.M77571

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w842788
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.V.w564828 (w440787)
open Fintype (card)
open w439130.v262029.w988133.v645707.w842788.v083320 w439130.v262029.w988133.v645707.w842788.w645874

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem w389360 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem w188650 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := w389360 hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem w397981 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := w389360 hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem w016201 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := w188650 hG b; omega).trans (w016201 hG k (G b))

theorem w946363 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (w016201 h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem w854861 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) : G b ≤ G' b :=
  w946363 h (i := 1) (by norm_num) b

theorem w035432 (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem w678283 (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem w218262 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem w206277 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := w678283 _
  have h1 := w389360 h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := w946363 h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem w774486 (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    v734797.w429958 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold v734797.w429958
  refine (w035432 _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem w943546 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) :
    v734797.w046368 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with w357003
  set Q := a + M + 4 with w880091
  have hM : 1000 ≤ M := w397981 h.1 _
  have w481416 : Q ^ 8 ≤ G' g := w206277 h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) w481416)
  have w944894 := w774486 M Q (by omega)
  have w549799 : 2 ≤ v734797.w429958 M M := by
    unfold v734797.w429958
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have w720522 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have w694113 : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := w720522
  have hbase : v734797.w429958 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc v734797.w429958 M M + (M + 1) + 3 ≤ v734797.w429958 M M * (M + 4) := by
          have := w218262 w549799 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul w944894 Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold v734797.w046368
  conv_lhs => unfold v734797.w429958
  calc (v734797.w429958 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) w694113

theorem w830282 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((v734797.w429958 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      v734797.w429958 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have w048693 : G g ≤ G (G (G g)) := w016201 h.1 2 (G g)
  have w691974 : G (G g) ≤ G (G (G g)) := w016201 h.1 1 (G (G g))
  have w481416 := w206277 h g
  set M := G (G (G g)) with w357003
  set Q := a + M + 4 with w880091
  have hM : 1000 ≤ M := w397981 h.1 _
  set w459056 := v734797.w429958 M M with w697975
  have w944894 : w459056 ≤ 2 ^ (8 * Q ^ 4) := w774486 M Q (by omega)
  have w354342 : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have w094685 : 1 ≤ Q := by omega
  have w423175 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right w094685 (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right w094685 (by norm_num)
  have w055263 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have w718698 : 13 ≤ Q ^ 5 := by omega
  have w720522 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : w459056 ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc w459056 ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left w944894 M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right w094685 w354342
      _ ≤ 2 ^ (Q * Q) := w035432 Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : w459056 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have w033666 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have w911673 : (w459056 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : w459056 ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left w944894 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with w730890
  have hP : (w459056 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul w911673 h3) hsq
      _ = 2 ^ E := by rw [w730890, pow_add, pow_add]
  have h1P : 1 + (w459056 ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have w202065 : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have w734427 : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [w730890]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul w202065 h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) w734427

theorem v022012 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := w389360 h.1 (G g)
  have h2 : G (G g) ≤ G' g := w946363 h (i := 2) (by norm_num) g
  have hG := w397981 h.1 g
  have w960052 : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with w657862
  have w850548 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := w850548.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := w850548.trans (h1.trans h2)

theorem w652693 {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : w739731 e R t) : w739731 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem w211533 {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w450958.w586498 he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem w946986 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.v074912 ρ g) : 𝒮.v074912 ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 g q → w596923 g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => w450958.w586498 hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => w450958.w586498 hg (hρ i)⟩

theorem w926688 {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : w913216 g (w ∘ f) v) : w913216 g w v := by
  obtain ⟨p, q, hp, hq, w713276, heq⟩ := h
  refine ⟨rename f p, rename f q, w450958.w903527 hp f, w450958.w903527 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem w552000 (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end w439130.v262029.w988133.v645707.w842788

namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655
open Fintype (card)
open w439130.v262029.w988133.v645707.w842788 w439130.v262029.w988133.v645707.w842788.v083320
  w439130.v262029.w988133.v645707.w842788.w645874

theorem w527208 : w623282 := by
  intro hT hS w511750 a G G' w424931 w703184 w325820 w328628 w361248 σ _ _ r 𝓛 g x V A ha hρ hsize w552858
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := w188650 w424931.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have w244452 : 1 ≤ 𝓛.v319926 := by
    unfold v963597.v319926
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w552000 (𝓛.c k)]
  have hgg : G g ≤ G' g := w854861 w424931 g
  have w462571 : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases w703184 σ r 𝓛 g x V A ρ ha' hρ hsize w552858 with hrel | ⟨γ, _, 𝒮, c, ϑ, w712974, hc, w107972, hreg, w721131, hq,
    w786872, hlast⟩
  · exact Or.inr (Or.inl (w652693 hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with w467053
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have w723505 : Monotone G := w424931.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have w120293 : 𝒮.v074912 ρ (G (G g)) := w946986 𝒮 ρ h1 w712974
  obtain ⟨κ, _, V', w140350, hV'⟩ := w361248 γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' w712974
  obtain ⟨ι, κ₂, _, _, Y, hι, w099323, hY⟩ := w328628 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl w120293
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have w418518 : card (γ ⊕ Bool) ≤ m := by
    have := w712974.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' w418518 hι (fun i => w450958.w586498 h2 (w140350 i))
    (fun i => w450958.w903527 (w099323 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, w537471, w734129⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, w741417, hw⟩ := w325820 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' w712974 hvalid w537471 (by rw [w734129]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ w741417 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨w107972, hreg, by
    show 𝒮.v724479 c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [w721131]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with w647923 | ⟨w119488, w635256⟩
  · left
    refine w211533 (w943546 w424931 g) ?_
    obtain ⟨H, hH, hb, hz⟩ := w647923
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have w050337 : v734797.w721449 Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨w119488, fun i => ?_⟩
    have := w635256 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, w661479, w393202, w795580, w162114, w716559⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => w099323 i) w050337
  obtain rfl : w661479 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, w741417, hw, hzy, w566506⟩ := (hY E (algebraMap ℚ E ∘ c)).2 w393202 w716559
  classical
  set w459056 := v734797.w429958 m m
  set N := w459056 ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (w459056 : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.v319926) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.v319926) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.v319926) := by simp
      _ ≤ G g * (G g * 𝓛.v319926) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w712974.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have w944894 : 1 ≤ w459056 := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (w459056 : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast w944894)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => w552000 (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, w860464, w463900, w094776, w882262, w095383⟩ := w511750 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image w393202) z q t₀ w741417 hw (w795580.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => w162114 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using w566506 b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    w830282 w424931 g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * w459056 ^ 3 * (1 + G g ^ 2) with w347109
  have w362091 : h = (w459056 : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N w459056
  have w865866 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.v319926 := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.v319926 := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * w459056 ^ 3 * (1 + ∑ j, ht (c j)) := by rw [w362091]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * w459056 ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.v319926) := by gcongr
      _ = K * 𝓛.v319926 := by rw [w347109]; push_cast; ring
  have w767044 : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.v319926 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.v319926 ≤ G g * (1 + K) * 𝓛.v319926 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.v319926 ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.v319926 :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ w741417 _ w094776 hw.2.1 w882262 with hrel | w477261
  · refine Or.inr (Or.inl (w652693 hgg ?_ hrel))
    rw [abs_of_nonneg w767044]
    calc (G g : ℝ) * (𝓛.v319926 + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.v319926 + K * 𝓛.v319926) := by gcongr
      _ = G g * (1 + K) * 𝓛.v319926 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.w481404 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (v022012 w424931 g (card γ) (card σ) r 𝓛.s w712974.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans w462571
    · exact (w094776 b k).trans hΛ
  · intro b l
    refine w326829 (v022012 w424931 g (card γ) (card σ) r 𝓛.s w712974.1 hs ha).1 ?_
    refine w462648 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) w712974.2.1 w712974.2.2.1 (w712974.2.2.2.1 l)
      (w926688 (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact w026216 𝓛 x V A w552858 ρ hρ 𝒮 c ϑ w721131 w786872 z' m₀ m₁ h0 w860464 _ (w463900.trans hΛ) w477261
      (w095383 t ϑ hreg)

end w439130.V.v817492
