import P.M21329

noncomputable section
namespace w439130.V.w121505
open NumberField Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230
open w351061 (w719260)

namespace w378137

theorem w211533 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem v986156 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem v837297 {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, w854558 g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem v815322 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}
    (𝒜 : V.v420879 q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem w112336 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}
    (𝒜 : V.v420879 q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    w078076 x (𝒜.t i j) :=
  (𝒜.w817967 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem w589636 (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (w589636 m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem w533119 {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((w630835 1 S : ℕ+) : ℕ) ∣ ((v038148 M : ℕ+) : ℕ) := by
  rw [w630835, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (w589636 _ S).trans (Nat.factorial_dvd_factorial h)

theorem w616715 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem w116270 {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem w536779 (g : ℕ) :
    g + 1 + w353121 (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : w353121 (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [w353121]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + w353121 (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (w116270 h₄)))

theorem w723943 (g : ℕ) :
    size (g + 1 + w353121 (g + 1) 5) * 2 ^ size (g + 1 + w353121 (g + 1) 5) ≤ w350872 g := by
  set m := g + 1 + w353121 (g + 1) 5
  have hm := w536779 g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end w378137

open w378137 in
theorem w752712 : w378137 := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P w654338
  obtain ⟨z, w138866, w338755, hloc, w762077⟩ := hP k V F P
  obtain ⟨hτ, w107538, w197245⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (w338755 _).2 (w112336 𝒜 (w654338 i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := v837297 𝒜.independent hτ
      D := fun i => w107538 i
      dual := fun i j => by
        rw [w197245]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      w348245 := w762077
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := v815322 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := w723943 g
  have w240261 : size (g + 1 + w353121 (g + 1) 5) ≤ w350872 g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.w131981 (g + 1) 2 (g + 1) 1
  · right
    intro w i w113067 j
    have w692249 : ∀ i j, 𝒢.w799124 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (v986156 _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, w692249 i j⟩) (hA k V q s 𝒜 w107538 w197245).1 w
    have hB₁ : 1 ≤ w.bound (w630835 1 (size (g + 1 + w353121 (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (w113067.2 i₀ (w654338 i₀) _ hB₁ (fun j => ?_) j).trans
      (w616715 hL w (w533119 hS))
    rw [← w138866]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        w966260.w930355.v721114 2 (size (g + 1 + w353121 (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra w713276
      push Not at w713276
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => w713276 H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + w353121 (g + 1) 1) ≤ w350872 g :=
      (w666759 (by
        have : w353121 (g + 1) 1 ≤ w353121 (g + 1) 5 := by
          unfold w353121; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans w240261
    refine w211533 hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← w138866]
    exact hz

end w439130.V.w121505
