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

theorem w433810 : v489123 η ≤ η := by linarith [Real.add_one_le_exp (v489123 η), w550942.w792739 hη w018422]

theorem w402817 (hx : 0 < x) : lo η x * v489123 η ≤ v579514 η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (w550942.w970058 w018422 hx).le).trans_eq ?_
  rw [lo, v579514, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem w518708 (hx : 0 < x) : v579514 η x ≤ (1 + η) * lo η x := by
  rw [lo, v579514, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem w438767 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * v489123 η ≤ w207313 η Λ ∧ w207313 η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * v489123 η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => w402817 hη w018422 (hΛ l hl),
    Finset.sum_le_sum fun l hl => (w550942.w322425 hη w018422 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem w365669 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * v489123 η ≤ w262536 η Λ ∧ w262536 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * v489123 η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := w550942.w970058 w018422 (hΛ l hl)
    have le := w550942.w761320 hη (hΛ l hl)
    rw [show (v579514 η l ^ 2 - lo η l ^ 2) / 2 = (v579514 η l + lo η l) / 2 * (v579514 η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (w402817 hη w018422 (hΛ l hl)) (mul_nonneg pos.le (w550942.w837667 hη w018422))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [w518708 hη w018422 (hΛ l hl)])
      (w550942.w322425 hη w018422 (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem w426280 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + v066965 J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((w442390.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J w513829 => ?_) (h.mono fun J w513829 => ?_)
  · exact div_le_div_of_nonneg_right w513829.1 (hl J)
  · exact (div_le_div_of_nonneg_right w513829.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4)
include h0 h1 hη w018422

theorem w633269 (hL : 0 < L) (small : 3 * η < 1 - θ) : (w757148 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := w212542 h0 h1 hη w018422 hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem w960362 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ w757148 θ η L, w247121 η l ⊆ v383305 p := by
  intro l hl
  obtain ⟨low, high⟩ := w193655 h0 h1 hη w018422 (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem w245209 : (w757148 θ η L).card * v489123 η ≤ 2 :=
  (mul_le_mul (w637915 h0 h1 hη w018422) (w433810 hη w018422) (w550942.w837667 hη w018422) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure w703644 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : w745122 W n) : Prop where
  w870895 : w216828 ζ' (w262536 η Λ) (w207313 η Λ) lam
  exact : v307400 ζ' (w262536 η Λ)
  w305471 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem w703644.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ w005195 ξ : w745122 W n} (h : w703644 η Λ lam ζ' ζ) (e' : @w005195 = @ζ') (e : @ξ = @ζ) : w703644 η Λ lam w005195 ξ := by
  subst e' e
  exact h

theorem w472863 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : w090445 W n η Λ} (h : w071719 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p)
    (card : Λ.card * v489123 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) : ∃ ζ', w703644 η Λ lam ζ' (w158275 𝒥) := by
  obtain ⟨ζ', w870895, exact, w305471⟩ := h ne sub lam hl
  refine ⟨ζ', w870895, exact, fun E a hE => le_of_sq_le_sq ((w305471 E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem w268871 {A : v746865} {d : v622112 A} (hB : w212418 d fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        w703644 (v066965 J) (Λ J) (w682037 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => w394330 J (Λ J) / w682037 b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => w757148 θ (v066965 J) (Real.log J ^ b)
  have w865349 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * v066965 J < 1 - θ :=
    (w442390.const_mul 3).eventually_lt_const (by linarith)
  have w647818 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n, w556548 d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        w703644 (v066965 J) (Λ J) (w682037 b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, w865349, small, w839528 b one_pos, eventually_ge_atTop 2]
      with J w515110 ht small range w513829
    obtain ⟨hη, w018422⟩ := w684300 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := w193655 h0 h1 hη w018422 hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := w515110 (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (w238431 h0 hη w018422 hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' w453731 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      w472863 (hKN P h.1 h.2).2 hη.le (w633269 h0 h1 hη w018422 hL small)
        (w960362 h0 h1 hη w018422 low (high.trans h.1)) (w245209 h0 h1 hη w018422) (lam := w682037 b J)
        fun l hl => (mem l hl).2.trans w894491
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (w637915 h0 h1 hη w018422).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [v066965, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (w453731 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := w647818.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    w897219 (by omega) 2 (w865349.mono fun J ht => ?_), ?_⟩
  · exact w608784 h0 h1 (w684300 ht).1 (w684300 ht).2 (by positivity)
  · simpa only [pow_one] using w897219 (b := b) (by omega) 1 (f := fun J => w394330 J (Λ J))
      (w865349.mono fun J ht => by
        simpa only [pow_one] using w212542 h0 h1 (w684300 ht).1 (w684300 ht).2 (by positivity))

end w357961.w560388.w480668
