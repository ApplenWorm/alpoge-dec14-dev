module
public import P.M11504
public import P.M66229
public import P.M83340
import P.M36592

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w480668
open w075803 w075803.w700974 w080701

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (w018422 : η < 1 / 4)
include hη w018422

theorem w433810 : v489123 η ≤ η := by
  linarith [Real.add_one_le_exp (v489123 η), w550942.w792739 hη w018422]

theorem w402817 (hx : 0 < x) : lo η x * v489123 η ≤ v579514 η x - lo η x := by
  have ratio : v579514 η x = lo η x * Real.exp (v489123 η) := by
    rw [v489123, Real.exp_log (div_pos (by linarith) (by linarith)), lo, v579514, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v489123 η)) (w550942.w970058 w018422 hx).le]

theorem w518708 (hx : 0 < x) : v579514 η x ≤ (1 + η) * lo η x := by
  rw [v579514, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem w710162 (hx : 0 < x) : lo η x ^ 2 * v489123 η ≤ (v579514 η x ^ 2 - lo η x ^ 2) / 2 ∧
    (v579514 η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * v489123 η) := by
  have a₀ := w550942.w970058 w018422 hx
  have h₁ := w402817 hη w018422 hx
  have h₂ := w550942.w322425 hη w018422 hx
  have h₃ := w518708 hη w018422 hx
  have s₀ := w550942.w761320 hη hx
  have w₀ := w550942.w837667 hη w018422
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (v579514 η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ v579514 η x + lo η x),
      mul_le_mul_of_nonneg_left (show v579514 η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * v489123 η)]

theorem w438767 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * v489123 η ≤ w207313 η Λ ∧
      w207313 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * v489123 η := by
  rw [w207313, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => w402817 hη w018422 (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (w550942.w322425 hη w018422 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem w365669 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * v489123 η ≤ w262536 η Λ ∧
      w262536 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * v489123 η := by
  rw [w262536, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (w710162 hη w018422 (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (w710162 hη w018422 (hΛ l hl)).2⟩

end Windows

theorem w426280 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + v066965 J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + v066965 J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add w700974.w442390).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J w513829 => div_le_div_of_nonneg_right w513829.1 (hl J)
  · exact h.mono fun J w513829 => (div_le_div_of_nonneg_right w513829.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4)
include h0 h1 hη w018422

theorem w633269 (hL : 0 < L) (small : 3 * η < 1 - θ) : (w757148 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := w212542 h0 h1 hη w018422 hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem w960362 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ w757148 θ η L, w247121 η l ⊆ v383305 p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := w193655 h0 h1 hη w018422 (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem w245209 : (w757148 θ η L).card * v489123 η ≤ 2 := by
  exact (mul_le_mul (w637915 h0 h1 hη w018422) (w433810 hη w018422) (w550942.w837667 hη w018422)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure w703644 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : w745122 W n) : Prop where
  w870895 : w216828 ζ' (w262536 η Λ) (w207313 η Λ) lam
  exact : v307400 ζ' (w262536 η Λ)
  w305471 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem w703644.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ w005195 ξ : w745122 W n} (h : w703644 η Λ lam ζ' ζ) (e' : @w005195 = @ζ')
    (e : @ξ = @ζ) : w703644 η Λ lam w005195 ξ := by
  subst e' e
  exact h

theorem w472863 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : w090445 W n η Λ} (h : w071719 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) (card : Λ.card * v489123 η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) : ∃ ζ', w703644 η Λ lam ζ' (w158275 𝒥) := by
  obtain ⟨ζ, zeta, exact, w305471⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := w305471 E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem w268871 {A : v746865} {d : v622112 A}
    (hB : w212418 d fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          w703644 (v066965 J) (Λ J) (w682037 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => w394330 J (Λ J) / w682037 b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, w924906, w917417⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b w917417
  have hb : b ≠ 0 := by omega
  have w865349 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [w839528 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h w513829
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := w745122 (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, w745122]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := w757148 θ (v066965 J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), w556548 d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          w703644 (v066965 J) (Λ J) (w682037 b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, w865349, (w700974.w442390.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (w907137 hb).eventually_ge_atTop 27, below]
      with J w513829 h3 hs w353514 hp
    obtain ⟨w512593, w173977⟩ := w684300 h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := w193655 h0 h1 w512593 w173977 hL
    obtain ⟨𝒥, hK, lifts⟩ := w513829 (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [v579514]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (w238431 h0 w512593 w173977 hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @w158275 _ _ _ _ _ _ _ (𝒥 P h h') ∧ w703644 (v066965 J) (Λ J) (w682037 b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := w472863 (hK P h.1 h.2).2 w512593.le
            (w633269 h0 h1 w512593 w173977 hL hs)
            (w960362 h0 h1 w512593 w173977 w353514 (by linarith [h.1])) (w245209 h0 h1 w512593 w173977)
            (lam := w682037 b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans w894491
          exact ⟨(@w158275 _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (w637915 h0 h1 w512593 w173977).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [w700974.v066965, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, w924906, hz, ?_, ?_⟩
  · exact w897219 hb 2 (f := fun J => w927159 J (Λ J))
      (w865349.mono fun J ht => w608784 h0 h1 (w684300 ht).1 (w684300 ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using w897219 hb 1 (f := fun J => w394330 J (Λ J))
      (w865349.mono fun J ht => by
        simpa only [pow_one] using w212542 h0 h1 (w684300 ht).1 (w684300 ht).2
          (pow_pos (by linarith) b))

end w357961.w560388.w480668
