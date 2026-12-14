module
public import P.M91701

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField w439130 MvPolynomial w403862

section Field
variable {F : Type} [Field F] [NumberField F]

private def w784456 {d q : ℕ} (num : InfinitePlace F → Fin d) (w254510 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  w254510 (Function.invFun num ρ)

open Classical in
private def w524666 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem w168721 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (w254510 : InfinitePlace F → Fin q) (w : InfinitePlace F) : w784456 num w254510 (num w) = w254510 w := by
  unfold w784456
  rw [Function.leftInverse_invFun hnum w]

private theorem w625474 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : w524666 num c (num w) i = c w i := by
  unfold w524666
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem w271417 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : w524666 num c ρ i = 0 := by
  unfold w524666
  rw [if_neg hρ]

private theorem w698675 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (w009678 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ w524666 num c ρ i ∧ w524666 num c ρ i ≤ 1 := by
  unfold w524666
  split_ifs
  · exact ⟨w009678 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def w447282 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (w916375 : w111218 N q (w818331 N t) → 𝓞 F)
    (y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : w111218 N q (w818331 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : w549288 N q d (w818331 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (w546357 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => w916375 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ w851471 N q d t * θ, (∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g,
      a, cc, gg, s₀, t₀] k

private theorem w490322 {N q d r₁ : ℕ} (z : w549288 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (w316436 (𝓞 F) j) = w267720 (fun b i => z (w549288.y b i)) j := by
  unfold w316436 w267720
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem w558653 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (w916375 : w111218 N q (w818331 N t) → 𝓞 F)
    (y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : w111218 N q (w818331 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ w818331 N t * ∑ j, B g.1 i j * y b j = w916375 g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, w916375 g' ^ w598375 N q t g' = (M : 𝓞 F) ^ w710829 N q t)
    (h₁ : (M₀ : 𝓞 F) * w267720 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (w267720 y j₂ + (w403562 : 𝓞 F) * w267720 y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : w813276 N q d (w818331 N t)) :
    eval (w447282 B w546357 y ε θ w916375 y' A a cc gg s₀ t₀) (w313563 N q d t (𝓞 F) B w546357 M M₀ w403562 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [w313563, w693312, w754774, w447282]
  · simp [w313563, w693312, w447282]
  · fin_cases k
    · simp [w313563, w693312, w447282]
    · simp [w313563, w693312, w447282]
  · simp only [w313563, w693312, w754774, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, w447282]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [w313563, w693312, w203002, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, w447282]
      exact sub_eq_zero.2 hA
    · simp [w313563, w693312, w447282, w490322, h₁]
    · simp [w313563, w693312, w447282, w490322, h₂]
    · simp [w313563, w693312, w447282, hb]

end Field

private theorem w310044 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (w851471 N q d t : ℝ)) ∧ 1 / (2 * (w851471 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (w851471 N q d t : ℝ)) * w851471 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (w851471 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ w851471 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem w804291 {N q d t : ℕ} (hd : 1 ≤ d) : N * w786239 N q ≤ w493496 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * w786239 N q ≤ 2 * d * N ^ 2 * w786239 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (w852908 N q t + w786239 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ w493496 N q d t := Nat.le_succ _

private theorem w949394 (N q d t : ℕ) : 2 * d * N ^ 2 * w852908 N q t ≤ w493496 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem w772453 {N q d t : ℕ} : 2 * d * N ≤ w493496 N q d t := by
  have hs : 1 ≤ w852908 N q t + w786239 N q := by unfold w786239; omega
  have h1 : N ≤ N ^ 2 * (w852908 N q t + w786239 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (w852908 N q t + w786239 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (w852908 N q t + w786239 N q) := by ring
    _ ≤ w493496 N q d t := Nat.le_succ _

private theorem w980520 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ w951485 N q d t := by
  have hA : 2 * d * N ≤ w493496 N q d t := w772453
  unfold w951485
  nlinarith [Nat.zero_le (w493496 N q d t * w851471 N q d t),
    Nat.zero_le (w710829 N q t * w823957 N q t * (8 * d * N + 8))]

private theorem w118744 {N q t : ℕ} (g : w111218 N q (w818331 N t)) : w598375 N q t g ≤ w710829 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * w818331 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, w818331 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * w818331 N t := by simp
  unfold w598375 w710829
  calc w852908 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - w786239 N q ≤ w852908 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ w852908 N q t * (N * w818331 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = w852908 N q t * N * w818331 N t := by ring

private theorem w469300 {N q t : ℕ} (hN : 1 ≤ N) : N * N + w051587 N q + N * w818331 N t ≤ w710829 N q t := by
  have hs : w051587 N q + 4 ≤ w786239 N q := by unfold w786239; omega
  have hr : 0 < w818331 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < w786239 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (w786239 N q * w818331 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : w051587 N q ≤ N * N * (w786239 N q * w818331 N t) :=
    le_trans (by omega : w051587 N q ≤ w786239 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have w694113 : N * w818331 N t ≤ N * N * (w786239 N q * w818331 N t) :=
    calc N * w818331 N t ≤ N * w818331 N t * (N * w786239 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (w786239 N q * w818331 N t) := by ring
  unfold w710829 w852908
  calc N * N + w051587 N q + N * w818331 N t ≤ 3 * (N * N * (w786239 N q * w818331 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (w786239 N q * w818331 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * w786239 N q * (t + 1) * N * w818331 N t := by ring

private theorem w682078 (w151872 cN w593578 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (w420040 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ w593578 N q d t u * hh) :
    1 + (N : ℝ) * N + ((w851471 N q d t + 1 : ℕ) : ℝ) * d + (((w051587 N q : ℕ) : ℝ) * 1 + (N : ℝ) * w818331 N t) + L +
      ((w818331 N t + w710829 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ w712664 w151872 cN w593578 N q d t u * hh := by
  have hg := w469300 (q := q) (t := t) hN
  have w083233 : N * N + (w851471 N q d t + 1) * d + w051587 N q + N * w818331 N t + 1 +
      (w818331 N t + w710829 N q t) * cN N q d t u + w593578 N q d t u ≤ w712664 w151872 cN w593578 N q d t u := by
    unfold w712664
    nlinarith [Nat.zero_le (w851471 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((w710829 N q t + w818331 N t + w851471 N q d t * d + d) * w593578 N q d t u),
      Nat.zero_le ((w710829 N q t + w818331 N t + w851471 N q d t * d + d + 4) * w151872 N q d t u)]
  have w555264 : ((N * N + (w851471 N q d t + 1) * d + w051587 N q + N * w818331 N t + 1 +
      (w818331 N t + w710829 N q t) * cN N q d t u + w593578 N q d t u : ℕ) : ℝ) ≤ w712664 w151872 cN w593578 N q d t u := by
    exact_mod_cast w083233
  push_cast at w555264 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((w851471 N q d t : ℝ) + 1) * d + w051587 N q + N * w818331 N t := by positivity
  have w456038 := le_mul_of_one_le_right hC w420040
  have w475049 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (w818331 N t : ℝ) + w710829 N q t)
  have w303567 := mul_le_mul_of_nonneg_right w555264 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem w769241 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem w672769 {N q d t : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {w144611 : ℝ} (w751008 : (N : ℝ) ≤ w144611) (w180920 : (w493496 N q d t : ℝ) ≤ w144611) (heR : (w851471 N q d t : ℝ) ≤ w144611)
    (w447218 : (w951485 N q d t : ℝ) ≤ w144611) (w827896 : 10 ≤ w144611) (l : w549288 N q d (w818331 N t)) :
    w183004 N q d t c' h' l ≤ 5 * w144611 ^ 2 := by
  have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ w851471 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := w310044 N q d t
  have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have w190203 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have w190548 : (w493496 N q d t : ℝ) * w851471 N q d t ≤ w144611 ^ 2 := by
    rw [sq]; exact mul_le_mul w180920 heR he0 (by linarith)
  have w404045 : w144611 ≤ w144611 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (w493496 N q d t : ℝ) + 1 / (2 * w851471 N q d t) ≤ _
    nlinarith
  · show 2 * (w493496 N q d t : ℝ) + c' ρ i + 1 / (2 * w851471 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (w493496 N q d t : ℝ) - (w852908 N q t * ∑ i, c' ρ i + N * w786239 N q) + 1 / (2 * w851471 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ w852908 N q t := Nat.cast_nonneg _
    have w403622 : ((2 * d * N ^ 2 * w852908 N q t : ℕ) : ℝ) ≤ w493496 N q d t := by exact_mod_cast w949394 N q d t
    push_cast at w403622
    have w456038 := mul_le_mul_of_nonneg_left hs hl
    have w679712 : (0 : ℝ) ≤ (N : ℝ) * w786239 N q := by positivity
    nlinarith
  · show (w951485 N q d t : ℝ) ≤ _
    nlinarith
  · show (w951485 N q d t : ℝ) ≤ _
    nlinarith
  · show (w951485 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (w493496 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (w493496 N q d t : ℝ) + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t ≤ _
      nlinarith
    · show (w951485 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (w951485 N q d t : ℝ) ≤ _
      nlinarith
    · show (w951485 N q d t : ℝ) ≤ _
      nlinarith

private theorem w562306 {N q d t u : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : w549288 N q d (w818331 N t)) : w183004 N q d t c' h' l ≤ w898457 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, w754179⟩ := w818159 N q d t u
  have w347809 : 5 * w578262 N q d t u ^ 2 ≤ 20 * w578262 N q d t u ^ 4 := by
    have : w578262 N q d t u ^ 2 ≤ w578262 N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have w942730 : 5 * (w578262 N q d t u : ℝ) ^ 2 ≤ w898457 N q d t u := by
    exact_mod_cast w347809.trans (w356844 N q d t u)
  exact (w672769 hN w110546 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast w754179) l).trans w942730

private theorem w902109 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (w754179 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have w924906 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have w604278 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem w931441 (N q d t u : ℕ) :
    d * (2 * w493496 N q d t * w851471 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      w898457 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, w754179⟩ := w818159 N q d t u
  exact (w902109 hN hq hd hA he w754179).trans (w356844 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem w372413 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (w513829 : 0 ≤ J) {ψ : 𝓞 F} {w916375 : w111218 N q (w818331 N t) → 𝓞 F}
    (hψ : v896959.w168457 ψ ≤ ((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t) * J)
    (hu : ∀ g, v896959.w168457 (w916375 g) ≤ (8 * d * N + 8) * J) :
    v896959.w168457 (ψ * ∏ g, w916375 g ^ w598375 N q t g) ≤ (w951485 N q d t : ℝ) * J := by
  have hsum : ∑ g, v896959.w168457 (w916375 g ^ w598375 N q t g) ≤
      (w823957 N q t : ℝ) * w710829 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, v896959.w168457 (w916375 g ^ w598375 N q t g)
        ≤ ∑ _g : w111218 N q (w818331 N t), (w710829 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (w200685 _ _).trans (mul_le_mul (by exact_mod_cast w118744 g)
            (hu g) (w779849 _) (Nat.cast_nonneg _))
      _ = (w823957 N q t : ℝ) * w710829 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [w111218, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, w823957]
          push_cast
          ring
  have hle := (w137327 ψ _).trans (add_le_add hψ ((w755273 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := w310044 N q d t
  have hw : ((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t : ℝ) +
      (w823957 N q t : ℝ) * w710829 N q t * (8 * d * N + 8) ≤ w951485 N q d t := by
    unfold w951485
    push_cast
    have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ w851471 N q d t := Nat.cast_nonneg _
    have w190548 : (0 : ℝ) ≤ w493496 N q d t * w851471 N q d t := mul_nonneg w671926 he0
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc v896959.w168457 (ψ * ∏ g, w916375 g ^ w598375 N q t g)
      ≤ ((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t) * J +
        (w823957 N q t : ℝ) * w710829 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * w493496 N q d t + 1 / (2 * w851471 N q d t)) * w851471 N q d t + 2 * w493496 N q d t : ℝ) +
        (w823957 N q t : ℝ) * w710829 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (w951485 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw w513829

private theorem w064112 {N q d t u : ℕ} (hN : 2 ≤ N) (w110546 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {w254510 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (w513829 : 0 ≤ J) (hI : w391704 N q d t B w254510 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {w916375 : w111218 N q (w818331 N t) → 𝓞 F}
    {y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : w111218 N q (w818331 N t) → 𝓞 F} {M : ℤ}
    (hF : w977125 N q d t B T a y o J w916375 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {w403562 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : w470308 N q d t u y o' J j₁ j₂ w403562 M₀ a' cc gg s₀ t₀ h') (l : w549288 N q d (w818331 N t)) :
    v896959.w168457 (w447282 B (w784456 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ l) ≤
      w183004 N q d t (w524666 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w562518 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ w951485 N q d t := by exact_mod_cast w980520 (q := q) (t := t) (by omega)
  push_cast at w562518
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show v896959.w168457 (y b i) ≤ 2 * J
    have w376869 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.w467727 b i]
  · exact hI.w382219 ρ
  · show v896959.w168457 (ε ρ * ∑ j, B (w784456 num w254510 ρ) i j * y b j) ≤
      (2 * w493496 N q d t + w524666 num c ρ i + 1 / (2 * w851471 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [w168721 hI.inj, w625474 hI.inj]
      exact hI.w507740 w i b
    · rw [hI.zero ρ hρ, zero_mul, w214858, w271417 c hρ, add_zero]
      exact mul_nonneg (by positivity) w513829
  · show v896959.w168457 (ε ρ * θ) ≤
      (3 * w493496 N q d t - (w852908 N q t * ∑ i, w524666 num c ρ i + N * w786239 N q) + 1 / (2 * w851471 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [w625474 hI.inj]
      exact hI.w685517 w
    · rw [hI.zero ρ hρ, zero_mul, w214858]
      simp only [w271417 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * w786239 N q : ℕ) : ℝ) ≤ w493496 N q d t := by exact_mod_cast w804291 (t := t) w110546
      push_cast at hA
      have t0 := (w310044 N q d t).1
      have w671926 : (0 : ℝ) ≤ w493496 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) w513829
  · show v896959.w168457 (w916375 g) ≤ (w951485 N q d t : ℝ) * J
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

private theorem w177862 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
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

theorem w024915 : w894545 := by
  intro w151872 cN w593578 w926984 w674138 w254772 w945971 w226760 w055025 N q d t u hN F _ _ hd B w557112 T w254510 w461042 y hli c a J hc1 w009678
    w908846 w944431 w852349 w472461 hinf hfin hvol w513829 ξ hξ w786090 w336783
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (w038468 B)
  have w420040 : 1 ≤ w758976 B := by unfold w758976; linarith
  have w226872 : Real.log (w715702 B) ≤ w758976 B - 1 := by unfold w758976; linarith
  have hY : w151872 N q d t u + cN N q d t u + w593578 N q d t u + 1 ≤ w712664 w151872 cN w593578 N q d t u := by
    unfold w712664; exact Nat.le_mul_of_pos_left _ (by positivity)
  have w588374 : 4 ≤ w712664 w151872 cN w593578 N q d t u := by
    unfold w712664
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ w712664 w151872 cN w593578 N q d t u → (k : ℝ) * w758976 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) w513829
  have w984489 : 4 ≤ J := by
    have w251704 : (4 : ℝ) ≤ w712664 w151872 cN w593578 N q d t u := by exact_mod_cast w588374
    nlinarith
  have w632629 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := w926984 N q d t u hN F hd B w557112 w254510 y hli c J hc1 w009678 hinf (hcF _ (by omega))
  obtain ⟨w916375, y', A, M, hF⟩ :=
    w674138 N q d t u hN F hd B w557112 T w461042 y hli a J w908846 w944431 w852349 w472461 hfin hI.w467727 (hcF _ (by omega))
  obtain ⟨j₁, j₂, w403562, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    w254772 N q d t u hN F hd B y hli J hI.w467727 (hcF _ (by omega)) ξ hξ w786090 w336783
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w532320 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have w232958 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos w532320.le hneg.le
    linarith [hP.h_pos]
  have w133564 : v023688 M ≤ J := hF.w721049.trans (hcF _ (by omega))
  have w860387 : v023688 M₀ ≤ J := hP.w048669.trans (hcF _ (by omega))
  have hsize := w064112 hN w110546 w632629 hI hF hP
  refine ⟨w447282 B (w784456 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀, w784456 num w254510, M, M₀, w403562, j₁, j₂,
    w524666 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      w246440 := w698675 num hc1 w009678
      hb := w232958
      w837950 := hP.w837950
      w833129 := hP.w833129
      w031609 := ?_
      ne := ?_
      small := ?_ }
  · exact w558653 B (w784456 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ M M₀ w403562 j₁ j₂ hF.w624367 hF.w207501
      hP.w839619 hP.w793289 hP.w388209
  · intro x m
    refine w212577 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (w526282 _ m).trans ((w267374 hN B (w784456 num w254510) M M₀ w403562 hP.w837950 j₁ j₂ x).trans
      ((w792253 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (w682078 w151872 cN w593578 (by omega) w420040 w226872 hF.w721049 hP.w048669))))
  · exact w562306 hN w110546 (w698675 num hc1 w009678) w232958 hP.h_le
  · have w942730 : ∀ n : ℕ, n ≤ w898457 N q d t u → (n : ℝ) * J ≤ w898457 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w632629
    obtain ⟨hNB, -, w600512, -, -, hwB, w754179⟩ := w818159 N q d t u
    have w959680 : d * w951485 N q d t ≤ w898457 N q d t u := by
      have := w356844 N q d t u
      have h2 : d * w951485 N q d t ≤ w578262 N q d t u * w578262 N q d t u := Nat.mul_le_mul w600512 hwB
      have h3 : w578262 N q d t u * w578262 N q d t u ≤ w578262 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have w490760 : 2 * d * N ≤ w898457 N q d t u := by
      have := w356844 N q d t u
      have h2 : d * N ≤ w578262 N q d t u * w578262 N q d t u := Nat.mul_le_mul w600512 hNB
      have h3 : w578262 N q d t u * w578262 N q d t u ≤ w578262 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : w447282 B (w784456 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ (w248012 0) =
          (∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g := rfl
      rw [hz]
      have hφ : v896959.w168457 ((∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g) ≤ (w951485 N q d t : ℝ) * J :=
        hsize (w549288.v054334)
      have w774950 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.w500788
      have hu0 : ∀ g, Algebra.norm ℤ (w916375 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.w004220 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (w916375 g) : ℤ) : ℝ) ^ w598375 N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) : ℝ)| +
          ∑ g, (w598375 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (w916375 g) : ℝ)| ≤
          v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g)) := by
        refine le_trans (le_of_eq ?_) (w900382 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast w774950)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, w945971 N q d t u _ _ _ _ _ J hN w110546 (by linarith) hvol hI.w109655 hF.w464261 hsum⟩
      calc v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g))
          ≤ d * v896959.w168457 ((∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g) := (w055025 d F hd _).1
        _ ≤ d * ((w951485 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * w951485 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := w942730 _ w959680
    | succ j =>
      have hz : w447282 B (w784456 num w254510) y ε θ w916375 y' A a' cc gg s₀ t₀ (w248012 (j + 1)) = cc := rfl
      rw [hz]
      have w667389 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.w007331
      refine ⟨?_, w226760 N q d t u h' _ J hN w110546 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (w900382 _)) (j + 1) (by omega) hj⟩
      have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) w632629
      calc v023688 (Algebra.norm ℤ cc) ≤ d * v896959.w168457 cc := (w055025 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.w267250.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := w942730 _ w490760
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.w905831) hP.w520187) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.w500788
    · exact Algebra.norm_ne_zero_iff.2 hP.w637925
    · exact Algebra.norm_ne_zero_iff.2 hP.w007331
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (w557112 f)
  · show v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ w898457 N q d t u * J
    have h1 := w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := w291279 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ)) (Algebra.norm ℤ gg)
    have w911673 := w729829 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have w795411 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
    obtain ⟨-, -, t2⟩ := w310044 N q d t
    have w747348 : v023688 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ)) ≤
        d * ((2 * w493496 N q d t * w851471 N q d t + 1 + 2 * w493496 N q d t) * J) := by
      refine (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.w166729.trans ?_) w579870)
      refine mul_le_mul_of_nonneg_right ?_ w632629
      nlinarith
    have w583709 : v023688 (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.w579190 w579870)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have w462446 : v023688 (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.w267250.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) w632629)) w579870)
    have w065034 : Real.log (w715702 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have w355749 : ∑ f, v023688 (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, v023688 (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (w055025 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((w177862 B f).trans (by
                have := mul_le_mul_of_nonneg_left w065034 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) w579870)
        _ = _ := by simp
    have w205450 : (d : ℝ) * (2 * w493496 N q d t * w851471 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ w898457 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (w931441 N q d t u)
      have e : ((d * (2 * w493496 N q d t * w851471 N q d t + 1 + 2 * w493496 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * w493496 N q d t * w851471 N q d t + 1 + 2 * w493496 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right w205450 w632629
    linarith only [h1, h2, h3, h4, h5, w911673, w747348, w583709, w462446, w355749, w133564, w860387, e1, e2]

end w439130.v447140.v804606
