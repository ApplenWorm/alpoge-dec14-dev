module

public import P.M11504
public import P.M25581
public import P.M25981
public import P.M69479
public import P.M09165
public import P.M50001
public import P.M55865

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.v113175
open w357961 w357961.w080701 w357961.w560388 w903466

section w057328
variable [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem v327209 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in v620471,
    s.w485201 a ≤ s.w485201 a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [w705811, w580555] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem w647204.mono {j a a' c c' : ℕ} (h : w647204 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    w647204 d n C₀ j a' c' := by
  filter_upwards [h, v327209 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem w018435.mono {C₁ : ℝ} {j a c c' : ℕ} (h : w018435 d n C₀ C₁ j a c) (hc : c ≤ c') :
    w018435 d n C₀ C₁ j a c' := by
  filter_upwards [h, v327209 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def v799669 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * v799669 j + 1729
omit K in
theorem w042783 (j : ℕ) : v799669 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [v799669, pow_succ]; omega

variable [w488775 (n : ℝ)] [w488775 (C₀ : ℝ)] [w488775 C]

theorem w183653 (hA : d.w339979 C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → v799669 j ≤ K.be → w647204 d n C₀ j a (v799669 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => w414779 hA a
  | succ j ih =>
    intro hj a₅ w789970 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ w789970)
    rw [v799669] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := w803773 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := v715385 hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := v395425 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := v224196 hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ w789970)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (v799669 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨w319233, f₅, w405401⟩ := h₅ c₄ (by omega)
    exact (w405401 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem w839896 (hA : d.w339979 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [w488775 C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → v799669 j + 225 ≤ K.be → w018435 d n C₀ C₁ j a (v799669 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (w441047 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' w789970 hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ w789970)
    have hS : v799669 (j + 1) = 2 * v799669 j + 1729 := rfl
    obtain ⟨a, w986238, h⟩ := w931502 hA h₀ C₁ hj a' (by omega)
    have h₁ := w183653 hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans w789970) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ w789970)) (by omega)
    obtain ⟨c, w382967, hc⟩ := h (v799669 (j + 1)) (by omega)
    exact w382967 ▸ hc h₁ (h₂.mono (by omega))

theorem w234926 (hA : d.w339979 C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [w488775 C₁] (w789970 : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in v620471, ∀ j : Fin n,
    ∀ (𝒮 : w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J →
      w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.w485201 5) (s.v739766 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := w042783 ((j : ℕ) + 1)
  exact (w839896 hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end w057328

open Classical in
def w370106 {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w090445 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * v489123 ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (w757149.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
            v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem w523809 {A : v746865} (d : v622112 A) {C : ℝ} (h : d.w339979 C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (w544947 : n ≤ m) (w387700 : C₀ ≤ m) (w452252 : C₁ ≤ m) (w922812 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (w740289 : Real.log J ^ (b * c) ≤ J) :
    w370106 d (fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : v080436 := ⟨m, b - 1, c, by omega, by omega⟩
  have : w488775 (n : ℝ) := ⟨Nat.cast_le.2 w544947⟩
  have : w488775 (C₀ : ℝ) := ⟨Nat.cast_le.2 w387700⟩
  have : w488775 C₁ := ⟨w452252⟩
  have : w488775 C := ⟨w922812⟩
  have all := w412563.1 ((w234926 (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((w537993 n (C₀ := C₀) (by omega)).and (w580555.and (w687751 2 1 (w439130.v113175.w056155 (by norm_num)) (w439130.v113175.v836415 (by intro _ _; omega))))))
  have w023496 : (7 : ℝ) ≤ Real.log J := (w056155 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have w513829 : (7 : ℝ) ≤ J :=
    w023496.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans w740289)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → v080436.v364617 ⟨J, l⟩ := fun l hl hl' => by
    have w462571 : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, w462571, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) w462571) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT w740289 w023496
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have w018422 : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    w465671 (p := p) (A.res p) n _ Λ hη w018422 (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (w513829.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.w637976 ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, w757149, w373821, w926297⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, w757149, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, w373821, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.v739766, Sc.t, Sc.v066965]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have w578199 : DependsOn (fun ω => E ω ≠ w398963 _ L ω) (I : Set v642603) := fun ω ω' hω => by
      simp only [w398963, w736670.2 hI hω, w736670.2 hI' hω]
    have := w926297 ⟨p, h₁, h₂⟩ hp E ⟨hE, (w432888 w578199).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.w485201, Sc.t]; linarith)

end w439130.v113175
