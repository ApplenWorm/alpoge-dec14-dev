module
public import P.M44901
public import P.M66326
public import P.M29208
public import P.M96058
public import P.M03419
public import P.M54493
public import P.M87508
public import P.M60906
public import P.M42796
public import P.M92776

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086
open w357961 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w022612 (w : w178017 L) (c c' w879939 cH m : ℕ) (q₀ : Nat.Primes) where
  sc : w816080
  sc₁ : w816080
  g : w566519
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  w255117 : ℕ → ℕ
  w875734 : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  w026254 : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  w387922 : ∀ n, w255117 n = w.m0 * N₀ * 2 ^ e n * v₁
  w228705 : w875734 = w255117 (2 * m)
  w390469 : ∀ n, 0 < w255117 n
  w037168 : v₁ = ⌈sc.T ^ w879939⌉₊
  w990192 : ∀ n ≤ 2 * m, sc.T ^ w879939 * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  w318824 : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  w181980 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * w879939 + 3) * ℓ
  w507635 : c' ≤ m
  w698387 : 2 ≤ ℓ
  w272391 : sc.Y ≤ 4 * sc.lo
  w038052 : w.w451918 c' sc g
  w490487 : w.w809109 ≤ ℓ
  w003863 : Real.log sc.Y ≤ ℓ
  w740741 : ℓ ≤ m
  w358998 : ℓ ^ c ≤ m
  w551512 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  w449399 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  w562556 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  w127995 : (m : ℝ) ^ c' ≤ sc.T
  w248289 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ w875734
  w388802 : Real.log w875734 ≤ m * ℓ ^ 2
  w467997 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ w255117 n ∧ Real.exp (ℓ ^ c) ≤ w255117 n
  w920849 : w.w451918 w879939 sc g
  w835297 : sc.T⁻¹ ≤ g.η
  w116731 : (q₀ : ℕ) ∈ w844987 L
  w993878 : (q₀ : ℝ) ≤ sc.T
  w755441 : g.K ≤ 2 * Lp
  w614845 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  w497348 : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  w304831 : ∀ Q ∈ Qs, w767388 L Q
  w109294 : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  w106949 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  w890196 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (w879939 * (2 * m + 2)) ≤ N₀
  w048968 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  w475851 : (m : ℝ) ^ (c' * w879939) ≤ g.β
  w425495 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log w875734 +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  w192845 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  w146888 : sc.T ≤ T'
  w813536 : T'⁻¹ ≤ sc.e
  w795916 : w.w819806 cH sc g T'
  w668008 : (g.β * T') ^ cH ≤ sc.G
  w129711 : sc.τ ≤ (T' ^ cH)⁻¹
  w350539 : g.β⁻¹ ≤ sc.τ
  w455031 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ w875734
  w347380 : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ w255117 n
  w767006 : Real.log q₀ ≤ Lp * g.η + 7 / m
  w118387 : g.η ≤ (m : ℝ)⁻¹
  w394508 : Real.log sc.T ≤ ℓ
  w373402 : Real.log (g.β * sc.T) ≤ ℓ
  w406701 : 2 ≤ Real.exp (Lp * g.η)
  w081707 : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem w564197 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : w135404 L)
    (c c' w879939 cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ w844987 L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : w178017 L) (P : w022612 w c c' w879939 cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨w444354, w718289⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have w110546 : 1 ≤ w444354 := w718289 ▸ Module.finrank_pos; obtain ⟨w761373, w190548⟩ : ∃ n : ℕ, n = c' + w879939 + 1 := ⟨_, rfl⟩
  obtain ⟨w482318, w117570⟩ : ∃ n : ℕ, n = 4 * (w761373 + 1) + w761373 * cH + c' * w879939 + c' + w879939 := ⟨_, rfl⟩
  obtain ⟨W, w040182⟩ : ∃ n : ℕ, n = (w482318 + w761373) * (c' + w879939 + cH) := ⟨_, rfl⟩
  obtain ⟨w269095, hBg⟩ : ∃ n : ℕ, n = W + w482318 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨w975295, w193155⟩ : ∃ n : ℕ, n = w761373 * cH + w761373 := ⟨_, rfl⟩
  obtain ⟨w617143, w922698⟩ : ∃ n : ℕ, n = w975295 * (w444354 + 1) := ⟨_, rfl⟩
  obtain ⟨w209388, hz3⟩ : ∃ n : ℕ, n = w975295 * (3 * w444354) := ⟨_, rfl⟩
  obtain ⟨w574720, w188328⟩ : ∃ n : ℕ, n = w975295 * (4 * w444354 + 1) := ⟨_, rfl⟩
  have w810694 : w617143 ≤ w574720 := by rw [w922698, w188328]; exact Nat.mul_le_mul_left _ (by omega)
  have w893487 : w209388 ≤ w574720 := by rw [hz3, w188328]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨w855708, w024491⟩ : ∃ n : ℕ, n = (w269095 + w761373) * 20 + w574720 + 1 := ⟨_, rfl⟩
  have w537358 : (w482318 + 1) * c' ≤ W := by rw [w040182]; exact Nat.mul_le_mul (by omega) (by omega)
  have w390048 : (w482318 + 1) * w879939 ≤ W := by rw [w040182]; exact Nat.mul_le_mul (by omega) (by omega)
  have w785563 : (w482318 + w761373) * cH ≤ W := by rw [w040182]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ w761373 := by omega
  obtain ⟨w691047, C, w819175, w223238⟩ :=
    w482337 L (A := (w855708 : ℝ)) (by exact_mod_cast (by omega : 0 < w855708))
  obtain ⟨w, w932404⟩ := hW C; obtain ⟨w809348, hBt⟩ : ∃ n : ℕ, n = ⌈w691047⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, w901225⟩ := w601231 L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨w067630, w108647⟩ : ∃ n : ℕ, n = (4 * B + 5) * w444354 + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = w067630 * (w482318 + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = w067630 * (w809348 + 1 + W) := ⟨_, rfl⟩
  obtain ⟨w962158, w547519⟩ : ∃ n : ℕ, n = p1 + p2 + w067630 + 4 * B + 2 * w879939 + 20 := ⟨_, rfl⟩
  refine ⟨w962158, ?_⟩
  have w733948 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ w067630) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : w067630 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [w733948.eventually (w223238 w w932404), w249988 (w962158 : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + w444354 + ⌈w.w809109 ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.w809109⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit w022436 w360158
  have w551070 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have w851464 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have w186593 : c' ≤ m := by omega
  have hdm : (w444354 : ℝ) ≤ m := by exact_mod_cast (by omega : w444354 ≤ m)
  have w076113 : w.w809109 ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.w809109 ^ 10⌉₊ ≤ m))
  have w906346 : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have w501531 : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have w683833 : Real.exp w.w809109 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.w809109⌉₊ ≤ m))
  have w695348 : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [w551070]
  have hu0 : (0 : ℝ) < m := by linarith only [w551070]
  have w589757 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have w075072 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have w324163 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have w225177 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, w551070])
  have w265392 : (4 : ℝ) ≤ m := by linarith only [w551070]
  have w606516 : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := w529376.w261539 w265392
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ w067630 := ⟨_, rfl⟩
  rw [← hT] at hxm
  have w857782 : 1 ≤ T := by rw [hT]; exact w589757 w067630
  have w404670 : 0 < T := by linarith only [w857782]
  have w438916 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ w857782 h
  have w735590 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos w404670 n
  have w984735 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ w857782
  have w070823 : ∀ n : ℕ, n ≤ w067630 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact w324163 n w067630 h
  have w989954 : (m : ℝ) ≤ T := by have := w070823 1 (by omega); rwa [pow_one] at this
  have w802001 : 200 ≤ T := by linarith only [w551070, w989954]
  have w479972 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := w438916 1 n h; rwa [pow_one] at this
  have w092051 : (m : ℝ) ^ 3 ≤ T := w070823 3 (by omega); have w868898 : (m : ℝ) ^ 4 ≤ T := w070823 4 (by omega)
  have w190203 : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have w154189 : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have w679150 : (q₀ : ℝ) ≤ T := w360158.trans (w070823 _ (by omega))
  have w721597 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (w324163 _ _ (by omega)).trans w022436
  have w563214 : 0 ≤ Real.log q₀ := Real.log_nonneg w154189
  have w169950 : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log w190203 w360158; rwa [Real.log_pow] at this
  have w459706 : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (w075072 (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := w070823 (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, w458178, w103363, w886686, w052094, w704184, w596092, w336380, w012822, w363980, w642288, w978798, hKL, htop, w675054,
    w938125⟩ := w360076 c c' w551070 w459706 w721597
  have w076856 : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have w214820 : Real.exp (Lp * η) ≤ q₀ :=
    w012822.trans (mul_le_of_le_one_right w190203.le (by have h := one_div_pos.2 w404670; linarith only [h]))
  have w460386 : Real.exp (Lp * η) ≤ T := w214820.trans w679150
  have w238992 : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [w214820, w360158, w075072 (2 * B)]
  obtain ⟨w731737, w040200⟩ := w529376.w752862 (E := Real.exp (K * η)) (K := (K : ℝ)) w551070 w190203 w360158
    (w070823 _ (by omega)) (w070823 _ (by omega)) w675054 w938125
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (w962158 : ℝ) * Real.log m := ⟨_, rfl⟩
  have w515152 : ∀ N : ℕ, N ≤ w962158 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [w225177])
  have w880112 : ∀ N : ℕ, N ≤ w962158 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) w225177).trans (w515152 N h)
  have w788689 : 2 ≤ ℓ := by have := w880112 2 (by omega); push_cast at this; linarith only [this]
  have w848464 : 1 ≤ ℓ := by linarith only [w788689]
  have w122429 : 0 ≤ ℓ := by linarith only [w848464]
  have w033673 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have w437162 : ℓ ≤ ℓ ^ c := le_self_pow₀ w848464 (by omega); have w137811 : ℓ ≤ m := w437162.trans w033673
  have w021025 : (2 * w879939 + 11 : ℝ) ≤ ℓ := by
    have := w880112 (2 * w879939 + 11) (by omega); push_cast at this; linarith only [this]
  have w913589 : Real.log m ≤ ℓ := by have := w515152 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have w148255 : Real.log q₀ ≤ ℓ := w169950.trans (w515152 _ (by omega))
  have w135360 : ∀ j : ℕ, w067630 * j ≤ w962158 → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact w515152 _ hj
  have w154330 : Real.log T ≤ ℓ := by have := w135360 1 (by omega); rwa [pow_one] at this
  have w996621 : Real.log (T ^ w482318 * T) ≤ ℓ := by rw [← pow_succ]; exact w135360 _ (by omega)
  have w858787 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := w529376.w773371 w122429 w137811
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ w975295)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (w984735 w975295)
  have w955495 : T ^ (-((w855708 : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← w718289]; exact w529376.w710263 w857782 w110546 (by omega)
  obtain ⟨w', ω, w844017, w466589, w553810, w625106, w972640, w408618, w487907, w503192, hΛ⟩ := hxm ζ w955495 hζ1
  rw [Real.rpow_natCast] at w972640
  rw [← w718289] at hΛ
  have hYW : T ^ W ≤ (w844017 : ℝ) := (w438916 W w855708 (by omega)).trans w972640; have w519258 : 1 ≤ T ^ W := w984735 W
  have w099874 : (1 : ℝ) ≤ w844017 := w519258.trans hYW
  obtain ⟨w844619, w538906, w997859⟩ := w529376.w480763 (W := W) (w809348 := w809348) (by linarith only [w802001]) w099874 w408618
    (by rw [hBt]; exact Nat.le_ceil w691047)
  have w165729 : (1 : ℝ) ≤ 2 * w844017 := by linarith only [w099874]
  have w362261 : Real.log (2 * (w844017 : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log w844619 w538906).trans (w135360 _ (by omega))
  have w146394 : Real.log (2 * (w844017 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [w165729]) w997859).trans w362261
  have w184674 : T ^ ((w269095 + w761373) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← w922698] at hΛ
    exact w529376.w421748 w857782 w819175 (w906346.trans w989954) (by omega) w972640 hΛ
  have w998374 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (w844017 : ℝ)) ≤ T := by
    push_cast; exact w529376.w783701 (by linarith only [w551070]) (w146394.trans w137811) w092051
  have w590447 : T ^ W ≤ T ^ w269095 := w438916 _ _ (by omega)
  have w439742 : T ^ W ≤ ω.Λ := (w438916 _ _ (by omega)).trans w184674
  have w798550 : w'.w809109 ^ 10 ≤ T := by rw [w553810]; exact w076113.trans w989954
  rw [hζ] at w487907
  obtain ⟨sc, sc₁, g, w938523, w626896, w964053, w064481, w550572, w366077, w340349, w548842, w563930, w709795, w952356, w310858, w142746, w596979,
    w443357, w750563, w312361, w486733, w333139, w193087, w080981⟩ := w694114.w626823 (w482318 := w482318) (w269095 := w269095) (W := W) (w975295 := w975295) w' ω w802001 hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) w503192 w998374
    (by linarith only [w146394, w137811, w989954]) w184674 w458178 w103363 w040200 w731737 hYW w439742 w487907 w798550
  have hP1 : (T ^ w482318 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact w438916 _ _ w537358
  have hP2 : (T ^ w482318 * T) ^ w879939 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact w438916 _ _ w390048
  have w169846 : (T ^ w482318 * T ^ w761373) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact w438916 _ _ w785563
  have w146135 : T ≤ T ^ w761373 := w479972 w761373 hA1
  have w263333 : (T ^ w761373) ^ cH ≤ T ^ w482318 := by rw [← pow_mul]; exact w438916 _ _ (by omega)
  have w888973 : w'.w819806 cH sc g (T ^ w761373) :=
    w193087 cH (T ^ w761373) w146135 w263333 w169846
      (by rw [← pow_mul]; exact inv_anti₀ (w735590 _) (w438916 _ _ (by omega)))
  obtain ⟨Z, w512847⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨w886510, w377641⟩ := w529376.w622856 w265392 w154189 w360158
  rw [← w512847] at w886510 w377641
  have w677183 : (m : ℝ) ≤ Z := by
    have := w324163 1 4 (by omega); rw [pow_one] at this; exact this.trans w886510
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (w844017 : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le w165729 w519258)
  have w345303 : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left w362261 (by positivity)
  have w906960 : Real.log X ≤ Z := w529376.w278131 w265392 w137811 w345303 w886510
  obtain ⟨Qs, hQs, w613879, hNX⟩ := w901225 Z X (w501531.trans w677183) hX1 w906960
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at w613879 hNX
  have w681601 : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have w628392 : (0 : ℝ) < N₀ := by exact_mod_cast w681601
  obtain ⟨w236637, w514537, w442698, w354342⟩ :=
    w529376.w839893 (N := (N₀ : ℝ)) w857782 w099874 (by rw [← hX]; exact w613879)
  have w510037 : Real.exp (ℓ ^ c) ≤ N₀ := w354342 _ w033673
  have hcard : (Fintype.card w'.D : ℝ) = w444354 := by exact_mod_cast w'.v462080.trans w718289.symm
  have w568529 : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast w110546
  have w989297 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.w949725.w768198
  have w554366 : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [w989297]) (by rw [w625106]; exact w695348)).trans w913589
  obtain ⟨e, v₁, w255117, hv₁, w004919, w287046, w219420, w581236, w806684, w365261, w525112⟩ :=
    w529376.w546308 (a := w879939) w568529 w857782 w154189 w'.w949725.w768198 w681601 w554366 w154330
  obtain ⟨w875734, w713750⟩ : ∃ n : ℕ, n = w255117 (2 * m) := ⟨_, rfl⟩
  have w310429 : (N₀ : ℝ) ≤ w875734 := by rw [w713750]; exact w365261 _
  have w961026 : (1 : ℝ) ≤ w875734 := (by exact_mod_cast w681601 : (1 : ℝ) ≤ N₀).trans w310429
  have w881697 : Real.log w875734 ≤ m * ℓ ^ 2 := by
    have w961853 : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (w735590 w879939)
    have w056908 : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [w989297]) (by positivity)) w961853
    have h3 := w806684 (2 * m)
    push_cast at h3
    rw [w713750, w525112]
    exact w529376.w899340 w628392 w056908 (by linarith only [w886510, w075072 4]) hX1 w568529 hNX w377641
      (by rw [Real.log_pow]; exact w515152 _ (by omega)) w345303 w563214 w148255 hu1 h3 w021025
  have w895698 : 0 ≤ Real.log w875734 := Real.log_nonneg w961026
  have w957396 : Real.log w875734 ≤ T := (w881697.trans w858787).trans w092051
  have w938553 : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm w858787 (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, w868898]
  have w179725 : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← w512847, w'.v462080, ← w718289]
    calc (4 * Z) ^ w444354 ≤ ((m : ℝ) ^ (4 * B + 5)) ^ w444354 :=
          pow_le_pow_left₀ (by linarith only [w886510, w075072 4]) w377641 w444354
      _ = (m : ℝ) ^ ((4 * B + 5) * w444354) := by rw [← pow_mul]
      _ ≤ T := w070823 _ (by omega)
  have w733197 : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← w512847]
    have := mul_le_mul_of_nonneg_right w851464 hu0.le
    linarith only [this, w606516, w886510]
  have w755198 : w.w809109 ≤ ℓ := by
    calc w.w809109 = Real.log (Real.exp w.w809109) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) w683833
      _ ≤ ℓ := w913589
  have w300150 : ∀ j : ℕ, 0 ≤ (T ^ w482318 * T) ^ j := fun j => (pow_pos (mul_pos (w735590 w482318) w404670) j).le
  have w750003 : 0 ≤ (T ^ w482318 * T ^ w761373) ^ cH := (pow_pos (mul_pos (w735590 w482318) (w735590 w761373)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ w761373, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, w255117 := w255117, w875734 := w875734,
      n_eq := w626896, n₁ := w709795, ω₁ := w563930.trans w938523.symm, T₁ := w952356.trans w964053.symm,
      e₁ := w310858.trans w064481.symm, τ₁ := w142746.trans w550572.symm, G₁ := w596979.trans w366077.symm,
      lo₁ := w443357.trans w340349.symm, Y₁ := w750563.trans w548842.symm,
      w026254 := hN₀, w387922 := w004919, w228705 := w713750, w390469 := w287046, w037168 := by rw [w964053]; exact hv₁,
      w990192 := fun n _ => by rw [w964053]; exact w219420 n, w318824 := fun n hn => w581236 hn,
      w181980 := fun n _ => w806684 n, w507635 := w186593, w698387 := w788689,
      w272391 := by rw [w548842, w340349]; linarith only [w099874], w038052 := w080981 c' (by omega) hP1,
      w490487 := by rw [w553810]; exact w755198, w003863 := by rw [w548842]; exact w146394, w740741 := w137811, w358998 := w033673,
      w551512 := by rw [w486733]; exact w886686, w449399 := by rw [w486733]; exact w642288,
      w562556 := by
        rw [w312361, w486733, w333139]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ w482318 * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ w482318 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ w482318 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (w735590 w482318).le,
      w127995 := by rw [w964053]; exact w070823 c' (by omega),
      w248289 := by rw [w548842, w312361, w964053]; exact (w514537 _ (w300150 c') hP1).trans w310429, w388802 := w881697,
      w467997 := fun n _ => by
        rw [w548842, w312361, w964053]
        exact ⟨(w442698 _ (w300150 c') hP1).trans (w365261 n), w510037.trans (w365261 n)⟩,
      w920849 := w080981 w879939 (by omega) hP2, w835297 := by rw [w964053, w486733]; exact w704184, w116731 := hsplit,
      w993878 := by rw [w964053]; exact w679150, w755441 := by rw [w333139]; exact hKL, w614845 := by rw [w486733, w964053]; exact w012822,
      w497348 := by rw [w486733]; exact ⟨w596092, w336380⟩, w304831 := fun Q hQ => (hQs Q hQ).1,
      w109294 := fun Q hQ => by rw [← w512847]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      w106949 := by rw [w964053]; exact w179725,
      w890196 := by
        rw [w548842, w312361, w964053, pow_mul (T ^ w482318 * T) w879939]
        exact w236637 _ (pow_nonneg (w300150 w879939) _) (pow_le_pow_left₀ (w300150 w879939) hP2 _),
      w048968 := by rw [w964053]; exact w938553,
      w475851 := by
        rw [w312361]; exact (pow_le_pow_left₀ hu0.le w989954 _).trans (w438916 _ _ (by omega)),
      w425495 := by
        rw [w312361, w486733, w366077]
        exact (w828649 hu0.le w989954 (by linarith only [w802001]) w076856.le w460386 w895698 w957396 w122429
          (w033673.trans w989954)).trans (w438916 _ w269095 (by omega)),
      depth_le := by
        rw [w312361, w486733, w964053]
        exact w221156 (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [w851464, h]) hu0 (w735590 w482318).le w076856.le w238992 (w070823 _ (by omega)),
      w192845 := by
        rw [w312361, w486733, w964053]
        exact w529376.w028071 w265392 (w735590 w482318).le w076856.le w238992 (w070823 _ (by omega)),
      w146888 := by rw [w964053]; exact w146135, w813536 := by rw [w064481], w795916 := w888973,
      w668008 := by rw [w312361, w366077]; exact w169846.trans w590447,
      w129711 := by rw [w550572]; exact inv_anti₀ (pow_pos (w735590 w761373) cH) w263333, w350539 := by rw [w312361, w550572],
      w455031 := by rw [w548842, w312361]; exact (w514537 _ w750003 w169846).trans w310429,
      w347380 := fun n _ => by rw [w548842, w312361]; exact (w442698 _ w750003 w169846).trans (w365261 n),
      w767006 := by rw [w486733]; exact w363980, w118387 := by rw [w486733]; exact w052094,
      w394508 := by rw [w964053]; exact w154330, w373402 := by rw [w312361, w964053]; exact w996621,
      w406701 := by rw [w486733]; exact w978798,
      w081707 := w733197 }, hℓ.le⟩

end w883580.Field.v690086
