module
public import P.M43376
public import P.M10947
public import P.M59124
public import P.M70161
public import P.M10074
public import P.M15707
public import P.M60849
public import P.M03445
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466


set_option maxHeartbeats 800000 in
theorem w421122 (hH : w416668) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : v298554 g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : w816080) (L : w169977) (G₀ e₀ ε₀ κ : ℝ)
      (w611616 : ∀ r k, w.w223076 sc'.ω (L.w990750 k) sc'.n (t.trunc r).w321324 G₀ G₀ e₀ sc'.τ ε₀)
      (w473444 : ∀ r k, w.w223076 sc'.ω (L.M k) sc'.n (t.trunc r).w321324 G₀ G₀ e₀ sc'.τ ε₀),
      L.w077896 c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : w131897 → ZMod (L.w990750 k)), w369767 X → w225675 ((w611616 r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : w131897 → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : w131897 → ZMod (L.M k)), w369767 X →
        -κ ≤ w530770 (w851296 w.A.tow058570 Z) ((w473444 r k).Y X)) ∧
      ∃ J' : w.w514595 sc' (L.M 0) (t.trunc L.n).w321324, J'.Y = (w473444 L.n 0).Y := by
  obtain ⟨cH, hF⟩ := w334618 hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, w934672⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have w750881 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t w147913 w217079 w054873 k w046396 w171581
  obtain ⟨⟨he, w665466⟩, hK, w491383, w874779, hlo, hΛ, w895748, w223238, w594193⟩ := hR
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  obtain ⟨w561615, w168745, w798747, w828013⟩ := w020183.w524386 w879478
  have w404670 : 0 < sc.T := by linarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w814361 : 0 < g.β := by linarith
  have w813904 : 1 ≤ g.β * sc.T := by nlinarith
  have w313674 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ w857782 hm).trans w874779
  have w548478 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ w813904 hm
  have w972640 := w020183.w177348 sc
  have w722820 : 1 ≤ sc.Y := by linarith [w972640.2]
  have w517172 : (sc.n : ℝ) ≤ sc.T := w020183.w971371 sc
  have w212725 : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 w147913).trans w517172
  have w553500 : sc.T ≤ sc.T ^ a := le_self_pow₀ w857782 (by omega)
  have w787238 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ w857782 (by norm_num)
  have w094685 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have w944431 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, w432422, hk, hu, w078937, w058702, w027935, hsize⟩ :=
    w634311 C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) w147913 (by linarith) (hq₀.trans w787238) (by positivity) (inv_le_one_of_one_le₀ w195375) w195375 le_rfl w722820
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := w020183.w551011 w195375 w404670.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul w750881 (Nat.succ_le_succ w147913)
          linarith
        refine le_trans ?_ w046396
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ w813904 h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 w404670.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, w549564, w836084, w369942, w065293, w452441, w854536, -⟩ := w169977.w264918 q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ w432422 (fun _ : w131897 => ()) (v724198.w307206 ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ w094685 h
  have w111665 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ w195375 (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le w195375 (w857782.trans w787238)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, w934672]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := w027935
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have w495978 : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans w171581
  have w766412 : b₁ ≤ b₀ := by omega
  have w624311 : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.w990750 j : ℕ) : ℝ) ∧
      ((L.w990750 j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [w169977.w990750, Nat.cast_pow, w549564, w836084, w369942, w452441]
    refine ⟨w111665 _ (by omega), w495978 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [w169977.M, Nat.cast_pow, w549564, w836084, w369942, w452441]
    refine ⟨w111665 _ (by omega), w495978 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have w646646 : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [w169977.M, Nat.cast_pow, w549564, w836084, w369942, w452441, Nat.sub_zero, hk]
  have w472980 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ w857782 (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have w601803 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
  have w441161 : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [w646646, ← div_eq_inv_mul, le_div_iff₀ w814361]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) w814361.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ w813904 h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := w046396
  have w014993 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := w020183.w551011 w195375 w404670.le (by omega)
  have w096465 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le w195375 (w857782.trans w553500)
  have w005553 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, w934672]; ring_nf
  have w607066 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := w005553
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left w404670.le w195375
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have w453387 : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (w553500.trans (le_mul_of_one_le_left (by positivity) w195375)).trans (le_self_pow₀ w096465 (by omega))
  have w666073 : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ w404670 w553500
  have w410528 : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (w313674 _ (by omega))
  have w737467 : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let w688360 : w816080 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.w694196, sc.w098468, sc.w746105, sc.w487912, w453387, by positivity, w666073, by positivity, w410528, w737467⟩
  have w453370 : 0 < sc.T ^ 20 := by positivity
  have w807069 : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ w857782 (by omega)
  have w021038 : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left w404670.le w195375
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ w813904 (by omega)
  have w501065 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ w453370 w807069
  have w744653 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (w313674 _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have w460154 : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left w404670.le w195375
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.w659948
      have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left w736210 sc.w126749 hee) 20
  let sc' : w816080 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.w694196, sc.w098468, sc.w746105.trans w787238, sc.w487912.trans w787238, w021038, by positivity, w501065, by positivity,
    w744653, w460154⟩
  have w217429 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← w934672]; exact pow_le_pow_right₀ w857782 (by omega)
  have w643445 : w386538 cH w688360 g (sc.T ^ a) := by
    have w000859 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, w934672]
        _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
    exact ⟨hK.trans w553500, w491383.trans w553500, w217429.trans w874779, w000859.trans hlo, w000859.trans hΛ, w895748,
      w020183.w601877 w223238 (inv_anti₀ (by positivity) w217429), w594193⟩
  have w513829 : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.w514595 w688360 q (t.trunc r).w321324) := by
    intro q _ r h1 h2
    refine hF w w688360 g (sc.T ^ a) w553500 le_rfl w643445 (pow_le_pow_right₀ w096465 (by omega))
      (inv_anti₀ (by positivity) (w217429.trans w874779)) le_rfl _ q ?_ (v088177.w744601 _)
      (v088177.w269961 _) h1 h2
    refine v088177.w984150 _ fun i => ?_
    show min (t.w785716 i) r - min (t.w785716 (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.w785716 0 = t.n := rfl
    omega
  let w611616 : ∀ r j, w.w223076 sc'.ω (L.w990750 j) sc'.n (t.trunc r).w321324 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (w513829 (L.w990750 j) r (w624311 j).1 (w624311 j).2)).tow223076
  let w473444 : ∀ r j, w.w223076 sc'.ω (L.M j) sc'.n (t.trunc r).w321324 ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (w513829 (L.M j) r (hM j).1 (hM j).2)).tow223076
  have w779249 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (w005553.trans (pow_le_pow_right₀ w813904 (by omega)))
  have w222996 : L.w077896 c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have w272835 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
    have w092362 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact w020183.w551011 w195375 w404670.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
    have w460012 : 1 ≤ sc.T ^ 20 := w857782.trans w787238
    refine
      { w654594 := ⟨⟨?_, le_rfl⟩, hK.trans w787238, w491383.trans w787238, w272835.trans w874779, w092362.trans hlo, w092362.trans hΛ,
          w895748, w020183.w601877 w223238 (inv_anti₀ (by positivity) w272835), w594193⟩
        w993878 := by rw [w549564]; exact hq₀.trans w787238
        n_eq := w452441.symm
        w804391 := by rw [w452441]; exact w147913
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [w452441]; linarith
        w599225 := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [w549564]
          refine w054873.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le w404670 w787238
          linarith
        w990192 := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, w549564, w836084]
          exact (pow_le_pow_right₀ w460012 (by omega)).trans hu
        w432583 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, w549564, w836084, w452441]
          exact w078937
        w059889 := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [w549564, w065293, w452441, div_le_iff₀ (by positivity)]
          have w768970 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.w694196 P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left w768970 (by positivity)
          linarith
        w627466 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [w549564, w065293]
          refine le_trans ?_ w027935
          gcongr
          · exact one_le_mul_of_one_le_of_one_le w195375 w460012
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [w452441, w836084, w369942, w065293, w549564]
          exact hsize
        w694187 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [w452441]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        w880505 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [w452441, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        w001496 := one_le_pow₀ w096465
        w198360 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            w607066.trans ((w548478 _ (by omega)).trans (hlo.trans w972640.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.w746105]
        w137594 := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [w452441]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left w404670.le w195375
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
  have w795835 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ w857782
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, w611616, w473444,
    w222996, w549564, w452441, by rw [w836084, w452441, w369942]; exact hk, rfl, ?_, ?_, w313674 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, w787238, hee, le_max_left _ _, w665466, w441161, ?_, ?_, ?_⟩
  · rw [w854536]; exact Nat.le_ceil _
  · rw [w854536]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
  · rw [w452441]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := w168745
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ w857782 (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact w178017.w514595.w847700 w _ hX
  · intro Γ Z w512847 hH r j X hX
    rw [w044525]
    exact w178017.w514595.w817524 w (Classical.choice (w513829 (L.M j) r (hM j).1 (hM j).2)) hX w512847 hH
  · exact w178017.w514595.v746314 w (sc' := sc')
      (Classical.choice (w513829 (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl w787238 w601803 w779249 le_rfl w441161

end w883580
