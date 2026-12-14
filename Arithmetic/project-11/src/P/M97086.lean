import P.M71633

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130 MvPolynomial w403862 w560503.w403862

section Field
variable {F : Type} [Field F] [NumberField F]

def w266604 {d q : ℕ} (num : InfinitePlace F → Fin d) (w254510 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  w254510 (Function.invFun num ρ)

open Classical in
def w920990 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem w386555 {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (w254510 : InfinitePlace F → Fin q) (w : InfinitePlace F) : w266604 num w254510 (num w) = w254510 w := by
  unfold w266604
  rw [Function.leftInverse_invFun hnum w]

theorem w686293 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : w920990 num c (num w) i =
        c w i := by
  unfold w920990
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem w575218 {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : w920990 num c ρ i = 0 := by
  unfold w920990
  rw [if_neg hρ]

theorem w289725 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (w009678 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ w920990 num c ρ i ∧ w920990 num c ρ i ≤ 1 := by
  unfold w920990
  split_ifs
  · exact ⟨w009678 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def w265433 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (w916375 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : w295913 N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (w546357 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => w916375 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ w121947 N q d t * θ, (∑ ρ, ε ρ) ^ w121947 N q d t * θ * ∏ g, w916375 g ^ w988487 N q t,
      a, cc, gg, s₀, t₀] k

theorem w863507 {N q d : ℕ} (z : w295913 N q d → 𝓞 F) (j : Fin N) :
    eval z (w947365 (𝓞 F) j) = w267720 (fun b i => z (w295913.y b i)) j := by
  unfold w947365 w267720
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem w738037 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (w546357 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (w916375 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ w362988 N q t * ∑ j, B g i j * y b j =
        w916375 (g, i) ^ w362988 N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, w916375 (g', i) ^ w988487 N q t = (M : 𝓞 F) ^ w492922 N q t)
    (h₁ : (M₀ : 𝓞 F) * w267720 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (w267720 y j₂ + (w403562 : 𝓞 F) * w267720 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : w291855 N q d) :
    eval (w265433 (t := t) B w546357 y ε θ w916375 y' A a cc gg s₀ t₀)
        (w404638 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [w404638, w826097, w327987, w265433]
  · simp [w404638, w826097, w265433]
  · fin_cases k
    · simp [w404638, w826097, w265433]
    · simp [w404638, w826097, w265433, w316148, Fintype.prod_prod_type]
  · simp only [w404638, w826097, w327987, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, w265433]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [w404638, w826097, w275360, w316148, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, w265433]
      exact sub_eq_zero.2 hA
    · simp [w404638, w826097, w265433, w863507, h₁]
    · simp [w404638, w826097, w265433, w863507, h₂]
    · simp [w404638, w826097, w265433, hb]

end Field

theorem w668297 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (w121947 N q d t : ℝ)) ∧ 1 / (2 * (w121947 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (w121947 N q d t : ℝ)) * w121947 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (w121947 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ w121947 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem w287823 {N q d t : ℕ} (hd : 1 ≤ d) : N * w786239 N q ≤ w493496 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * w786239 N q ≤ 2 * d * N ^ 2 * w786239 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (w852908 N q t + w786239 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ w493496 N q d t := Nat.le_succ _

theorem w204985 (N q d t : ℕ) : 2 * d * N ^ 2 * w852908 N q t ≤ w493496 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem w880019 {N q d t : ℕ} : 2 * d * N ≤ w493496 N q d t := by
  have hs : 1 ≤ w852908 N q t + w786239 N q := by unfold w786239; omega
  have h1 : N ≤ N ^ 2 * (w852908 N q t + w786239 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (w852908 N q t + w786239 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (w852908 N q t + w786239 N q) := by ring
    _ ≤ w493496 N q d t := Nat.le_succ _

theorem w628334 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ w993189 N q d t := by
  have hA : 2 * d * N ≤ w493496 N q d t := w880019
  unfold w993189
  nlinarith [Nat.zero_le (w493496 N q d t * w121947 N q d t),
    Nat.zero_le (w492922 N q t * w016952 N q t * (8 * d * N + 8))]

theorem w584329 {N q t : ℕ} (hN : 1 ≤ N) : N * N + w051587 N q + N * w362988 N q t ≤
    w492922 N q t := by
  have hs : w051587 N q + 4 ≤ w786239 N q := by unfold w786239; omega
  have hr : 0 < w362988 N q t := by unfold w362988; positivity
  have hs1 : 0 < w786239 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (w786239 N q * w362988 N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : w051587 N q ≤ N * N * (w786239 N q * w362988 N q t) :=
    le_trans (by omega : w051587 N q ≤ w786239 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have w694113 : N * w362988 N q t ≤ N * N * (w786239 N q * w362988 N q t) :=
    calc N * w362988 N q t ≤ N * w362988 N q t * (N * w786239 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (w786239 N q * w362988 N q t) := by ring
  unfold w492922 w852908
  calc N * N + w051587 N q + N * w362988 N q t ≤ 3 * (N * N * (w786239 N q * w362988 N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (w786239 N q * w362988 N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * w786239 N q * (t + 1) * N * w362988 N q t := by ring

theorem w507267 (w151872 cN w593578 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (w420040 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ w593578 N q d t u * hh) :
    1 + (N : ℝ) * N + ((w121947 N q d t + 1 : ℕ) : ℝ) * d +
        (((w051587 N q : ℕ) : ℝ) * 1 + (N : ℝ) * w362988 N q t) + L +
      ((w362988 N q t + w492922 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ w750042 w151872 cN w593578 N q d t u * hh := by
  have hg := w584329 (q := q) (t := t) hN
  have w083233 : N * N + (w121947 N q d t + 1) * d + w051587 N q + N * w362988 N q t + 1 +
      (w362988 N q t + w492922 N q t) * cN N q d t u + w593578 N q d t u ≤ w750042 w151872 cN w593578 N q d t u := by
    unfold w750042
    nlinarith [Nat.zero_le (w121947 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((w492922 N q t + w362988 N q t + w121947 N q d t * d + d) * w593578 N q d t u),
      Nat.zero_le ((w492922 N q t + w362988 N q t + w121947 N q d t * d + d + 4) * w151872 N q d t u)]
  have w555264 : ((N * N + (w121947 N q d t + 1) * d + w051587 N q + N * w362988 N q t + 1 +
      (w362988 N q t + w492922 N q t) * cN N q d t u + w593578 N q d t u : ℕ) : ℝ) ≤
               w750042 w151872 cN w593578 N q d t u := by
    exact_mod_cast w083233
  push_cast at w555264 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((w121947 N q d t : ℝ) + 1) * d + w051587 N q + N * w362988 N q t := by
    positivity
  have w456038 := le_mul_of_one_le_right hC w420040
  have w475049 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (w362988 N q t : ℝ) + w492922 N q t)
  have w303567 := mul_le_mul_of_nonneg_right w555264 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem w769241 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem w288806 {N q d t : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {w144611 : ℝ} (w751008 : (N : ℝ) ≤ w144611) (w180920 : (w493496 N q d t : ℝ) ≤ w144611) (heR : (w121947 N q d t : ℝ) ≤ w144611)
    (w447218 : (w993189 N q d t : ℝ) ≤ w144611) (w827896 : 10 ≤ w144611) (l : w295913 N q d) :
    w414595 N q d t c' h' l ≤ 5 * w144611 ^ 2 := by
  have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ w121947 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := w668297 N q d t
  have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have w190203 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have w190548 : (w493496 N q d t : ℝ) * w121947 N q d t ≤ w144611 ^ 2 := by
    rw [sq]; exact mul_le_mul w180920 heR he0 (by linarith)
  have w404045 : w144611 ≤ w144611 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (w493496 N q d t : ℝ) + 1 / (2 * w121947 N q d t) ≤ _
    nlinarith
  · show 2 * (w493496 N q d t : ℝ) + c' ρ i + 1 / (2 * w121947 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (w493496 N q d t : ℝ) - (w852908 N q t * ∑ i, c' ρ i + N * w786239 N q) + 1 / (2 * w121947 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ w852908 N q t := Nat.cast_nonneg _
    have w403622 : ((2 * d * N ^ 2 * w852908 N q t : ℕ) : ℝ) ≤ w493496 N q d t := by
      exact_mod_cast w204985 N q d t
    push_cast at w403622
    have w456038 := mul_le_mul_of_nonneg_left hs hl
    have w679712 : (0 : ℝ) ≤ (N : ℝ) * w786239 N q := by positivity
    nlinarith
  · show (w993189 N q d t : ℝ) ≤ _
    nlinarith
  · show (w993189 N q d t : ℝ) ≤ _
    nlinarith
  · show (w993189 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (w493496 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (w493496 N q d t : ℝ) + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t ≤ _
      nlinarith
    · show (w993189 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (w993189 N q d t : ℝ) ≤ _
      nlinarith
    · show (w993189 N q d t : ℝ) ≤ _
      nlinarith

theorem w116703 {N q d t u : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : w295913 N q d) : w414595 N q d t c' h' l ≤ w040448 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, w754179⟩ := w326244 N q d t u
  have w347809 : 5 * w044854 N q d t u ^ 2 ≤ 20 * w044854 N q d t u ^ 4 := by
    have : w044854 N q d t u ^ 2 ≤ w044854 N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have w942730 : 5 * (w044854 N q d t u : ℝ) ^ 2 ≤ w040448 N q d t u := by
    exact_mod_cast w347809.trans (w237624 N q d t u)
  exact (w288806 hN w110546 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast w754179) l).trans w942730

theorem w902109 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (w754179 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have w924906 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have w604278 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem w557017 (N q d t u : ℕ) :
    d * (2 * w493496 N q d t * w121947 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      w040448 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, w754179⟩ := w326244 N q d t u
  exact (w902109 hN hq hd hA he w754179).trans (w237624 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem w372413 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (w513829 : 0 ≤ J) {ψ : 𝓞 F}
    {w916375 : Fin q × Fin N → 𝓞 F}
    (hψ : v896959.w168457 ψ ≤ ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t) * J)
    (hu : ∀ g, v896959.w168457 (w916375 g) ≤ (8 * d * N + 8) * J) :
    v896959.w168457 (ψ * ∏ g, w916375 g ^ w988487 N q t) ≤ (w993189 N q d t : ℝ) * J := by
  have hsum : ∑ g, v896959.w168457 (w916375 g ^ w988487 N q t) ≤
      (w016952 N q t : ℝ) * w492922 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, v896959.w168457 (w916375 g ^ w988487 N q t)
        ≤ ∑ _g : Fin q × Fin N, (w492922 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (w200685 _ _).trans
              (mul_le_mul (by exact_mod_cast w065864 q t hN)
            (hu g) (w560503.w403862.w779849 _) (Nat.cast_nonneg _))
      _ = (w016952 N q t : ℝ) * w492922 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, w016952]
          push_cast
          ring
  have hle := (w137327 ψ _).trans (add_le_add hψ ((w755273 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := w668297 N q d t
  have hw : ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t : ℝ) +
      (w016952 N q t : ℝ) * w492922 N q t * (8 * d * N + 8) ≤ w993189 N q d t := by
    unfold w993189
    push_cast
    have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ w121947 N q d t := Nat.cast_nonneg _
    have w190548 : (0 : ℝ) ≤ w493496 N q d t * w121947 N q d t := mul_nonneg w671926 he0
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc v896959.w168457 (ψ * ∏ g, w916375 g ^ w988487 N q t)
      ≤ ((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t) * J +
        (w016952 N q t : ℝ) * w492922 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * w493496 N q d t + 1 / (2 * w121947 N q d t)) * w121947 N q d t + 2 * w493496 N q d t : ℝ) +
        (w016952 N q t : ℝ) * w492922 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (w993189 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw w513829

theorem w531669 {N q d t u : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {w254510 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (w513829 : 0 ≤ J) (hI : w667463 N q d t B w254510 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {w916375 : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : w509226 N q d t B T a y o J w916375 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {w403562 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : w137960 N q d t u y o' J j₁ j₂ w403562 M₀ a' cc gg s₀ t₀ h') (l : w295913 N q d) :
    v896959.w168457 (w265433 (t := t) B (w266604 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ l) ≤
      w414595 N q d t (w920990 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w562518 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ w993189 N q d t := by
    exact_mod_cast w628334 (q := q) (t := t) (by omega)
  push_cast at w562518
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show v896959.w168457 (y b i) ≤ 2 * J
    have w376869 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.w467727 b i]
  · exact hI.w382219 ρ
  · show v896959.w168457 (ε ρ * ∑ j, B (w266604 num w254510 ρ) i j * y b j) ≤
      (2 * w493496 N q d t + w920990 num c ρ i + 1 / (2 * w121947 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [w386555 hI.inj, w686293 hI.inj]
      exact hI.w507740 w i b
    · rw [hI.zero ρ hρ, zero_mul, w214858, w575218 c hρ, add_zero]
      exact mul_nonneg (by positivity) w513829
  · show v896959.w168457 (ε ρ * θ) ≤
      (3 * w493496 N q d t - (w852908 N q t * ∑ i, w920990 num c ρ i + N * w786239 N q) +
          1 / (2 * w121947 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [w686293 hI.inj]
      exact hI.w685517 w
    · rw [hI.zero ρ hρ, zero_mul, w214858]
      simp only [w575218 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * w786239 N q : ℕ) : ℝ) ≤ w493496 N q d t := by
        exact_mod_cast w287823 (t := t) w110546
      push_cast at hA
      have t0 := (w668297 N q d t).1
      have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) w513829
  · show v896959.w168457 (w916375 g) ≤ (w993189 N q d t : ℝ) * J
    exact (hF.w637182 g).trans (mul_le_mul_of_nonneg_right w562518 w513829)
  · exact hF.w141714 x
  · exact hF.w736049 g
  · fin_cases k
    · exact hI.w947658
    · exact hI.w166729
    · exact w372413 (by omega) w513829 hI.w166729 hF.w637182
    · exact hP.w566705
    · exact hP.w267250
    · exact hP.w579190
    · exact hP.w202884
    · exact hP.w353940

theorem w177862 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    v896959.w168457 (B f).det ≤ (N : ℝ) * N + N * Real.log (w715702 B) := by
  have w152520 : 0 < w715702 B := lt_of_lt_of_le one_pos (w038468 B)
  have w463900 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (w038468 B)
  refine w212577 _ (by positivity) ?_
  have h := w344355 (B f) (fun i j => w274596 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (w715702 B)) N, Real.exp_log w152520]
  exact mul_le_mul_of_nonneg_right (w769241 N) (pow_nonneg w152520.le _)

end Field

end w403962.w560503.w338905
