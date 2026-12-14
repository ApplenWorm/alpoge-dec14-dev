module
public import P.M77217
public import P.M58536

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w881762 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    w300491 p (w689035 R) (v129527 (w080701.w702044 p) fun _ : w502142 R => n) :=
  fun j => aeval (w317477 p (fun _ : w502142 R => n) (w080701.w702044 p)) (w549034 F R j)

def w859392 (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (fun _ : w502142 R => n) :=
  rename fun v => (⟨(w173391 R v.1.1, v.1.2), v.2⟩ : v973332 (fun _ : w502142 R => n))

def w369643 (R : ℕ) : w502142 R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def w966790 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ w206100 F x y → (l : ℤ) ^ k ∣ w206100 F 1 0

def w163691 : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    w348110 a₀ y m * w274711 a₀ y m = y.natAbs ∧ w274711 a₀ y m ∣ a₀.natAbs ∧ w375659 a₀ y m ∣ m.natAbs ∧
      m.natAbs / w375659 a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (w375659 a₀ y m) (w348110 a₀ y m)

def w056969 : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    w166787 r v ≤ r ^ 2 ∧ w870789 r v * w166787 r v ≤ v ∧
      (v : ℝ) - ((w870789 r v * (w166787 r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def w019573 : Prop :=
  w056969 → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, w351046 r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (w351046 r e a₀ y m) (w351046 r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (w351046 r e a₀ y m) (w348110 a₀ y m)

def w008338 : Prop :=
  w056969 → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (w375659 a₀ y m) - w372658 (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r e a₀ y m)

def w993199 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M w573261 G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ w573261 →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * w573261 + ((t₀ : ℝ) - 2) * G

def w726315 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((w317477 p dep (w080701.w702044 p) i) ^ e * w317477 p dep (w080701.w702044 p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : v973332 dep) : v129527 (w080701.w702044 p) dep) ^
        ((e - j) * p ^ j)}

def w732225 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : v129527 (w080701.w702044 p) (w635352 n))
    (E lam s M : ℝ) (τ : w502142 R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E →
    E ≤ k → A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k ⊓
        w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        w360719 p (fun _ : w502142 R => n) (w080701.w702044 p) (w369643 R) ((t : ℝ) - 1),
      w859392 p n R A - P ∈ w783971 p (w080701.w702044 p) n k (w881762 p n R F) *
        w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k

def w416914 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : v129527 (w080701.w702044 p) fun _ : w502142 R => n), 1 ≤ n → K ≤ k →
    B ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 ((k - K : ℕ) : ℝ) →
    w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (w502142 R) ℤ)) ^ K * B ∈
      (Submodule.span (w080701.w702044 p)
          {w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (w502142 R) ℤ)) ^ K} ⊔
        w783971 p (w080701.w702044 p) n k (w881762 p n R F)) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k

def w257447 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : v129527 (w080701.w702044 p) fun _ : w502142 R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 E ⊓
      w360719 p (fun _ : w502142 R => n) (w080701.w702044 p) (w369643 R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (w080701.w702044 p)
          {w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (w502142 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        w783971 p (w080701.w702044 p) n k (w881762 p n R F)) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k

def w564700 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (w080701.w702044 p) (fun _ : w502142 (r ^ 2 + 1) => n) (w664217 p (w080701.w702044 p) (w551180 r F x y))
      (w199037 p (fun _ : w502142 (r ^ 2 + 1) => n) (w080701.w702044 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def w711812 : Prop :=
  w635238 → w659270 → w965966 → w661995 → w496835 → w912642 → w726315 → w732225 → w416914 →
    w257447 → w564700 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → w977675 n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → w773433 n d e ν → w099654 n d k r K h e t₀

def w834345 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → w449064 2 d κ → Real.sqrt (2 * d) ≤ κ

def w231687 : Prop :=
  w654539 → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, w449064 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      w526686 n d (w117626 n d t) (w298934 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      w977675 n d (w117626 n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def w488101 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      w526686 2 d (w117626 2 d t) (w298934 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      w099654 2 d (w117626 2 d t) (w298934 2 d t) K h e t₀

def w469493 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → w433496 2 d κ → Real.sqrt (2 * d) ≤ κ

def w292930 : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, w433496 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      w526686 n d (w117626 n d t) (w298934 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      w977675 n d (w117626 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def w423167 : Prop := w966790 → w163691 → w056969 → w019573 → w008338 → w993199 → w297435

theorem w774928 (hC : w654539) (hP : w231687) (hP2 : w488101) (hK : w834345)
    (h5 : w078308) (hA : w711812) (h1 : w635238) (h2 : w659270) (h4 : w965966) (w911673 : w661995)
    (h7 : w496835) (w376869 : w912642) (hW : w726315) (w004267 : w732225) (hY : w416914) (hE : w257447)
    (w754179 : w564700) : w351741 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have w937202 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ w298934 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 hW w004267 hY hE w754179 n d _ _ K h e t₀ ν hd ht hr hA' w937202
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem w158371 (hP : w292930) (hP2 : w488101) (hK : w469493) (h5 : w864885)
    (hA : w711812) (h1 : w635238) (h2 : w659270) (h4 : w965966) (w911673 : w661995) (h7 : w496835)
    (w376869 : w912642) (hW : w726315) (w004267 : w732225) (hY : w416914) (hE : w257447) (w754179 : w564700) :
    w828922 w975574 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have w937202 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ w298934 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 hW w004267 hY hE w754179 n d _ _ K h e t₀ ν hd ht hr hA' w937202
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem w923056 (hL : w423167) (h1 : w966790) (h2 : w163691) (h3 : w056969) (h4 : w019573) (h5 : w008338)
    (w911673 : w993199) : w297435 := hL h1 h2 h3 h4 h5 w911673

end w439130.v447140
