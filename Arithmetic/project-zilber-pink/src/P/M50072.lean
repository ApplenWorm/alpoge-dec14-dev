module
public import P.M77306
public import P.M19182
public import P.M09036
public import P.M29208
import P.M24888
import P.M30483
import P.M98193
import P.M89921
import P.M68529
import P.M97575
import P.M48304
import P.M92078
import P.M68026
import P.M81132
import P.M56569
import P.M57453
import P.M31900
import P.M60849
import P.M03445
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w421122 (hH : w416668 L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (p₀ : v921748 L), ((p₀.1.P : ℕ) ∈ w883580.w844987 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : v887503 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : w816080) (G : w865716 (w.v072991 1) w.w809109) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.w990750 k) sc'.n (C.S r τ').w321324 G₀ G₀ e₀ sc'.τ ε₀)
      (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.M k) sc'.n (C.S r τ').w321324 G₀ G₀ e₀ sc'.τ ε₀),
      G.w077896 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.v641011, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.w809109 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : w131897 → w778835 w.D (G.w990750 k)), w369767 X → w225675 ((w611616 r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : w131897 → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : w131897 → w778835 w.D (G.M k)), w369767 X →
        -κ ≤ w530770 (w851296 w.W Z) ((w473444 r k τ').Y X)) ∧
      ∃ J' : w.w464112 sc' (G.M 0) (fun τ' => (C.S R τ').w321324), ∀ τ', (J' τ').Y = (w473444 G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := w334618 L hH
  obtain ⟨w189078, w190810⟩ : ∃ w189078, w189078 = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * w189078 + 5 := ⟨_, rfl⟩
  obtain ⟨aH, w934672⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨w396367, w223204⟩ : ∃ w396367, w396367 = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (w396367 + aH + 2 * a + w189078 + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ w201026 w221876 w151962 N₀ u hN₀ hcop hu w046396 w463900
  obtain ⟨⟨⟨he, w665466⟩, hK, w491383, w874779, hlo, hΛ, w895748, w223238, w594193⟩, -, w593843, w881279⟩ := hR
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w814361 : 0 < g.β := by linarith
  have w813904 : 1 ≤ g.β * sc.T := by nlinarith
  have w313674 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ w857782 hm).trans w874779
  have w548478 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ w813904 hm
  have w972640 := w020183.w177348 sc
  have w722820 : 1 ≤ sc.Y := by linarith [w972640.2]
  have w517172 : (sc.n : ℝ) ≤ sc.T := w020183.w971371 sc
  have w553500 : sc.T ≤ sc.T ^ a := le_self_pow₀ w857782 (by omega)
  have w787238 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ w857782 (by norm_num)
  have w460012 : 1 ≤ sc.T ^ 20 := w857782.trans w787238
  have w451795 := w.w949725.w451471 1
  have w336675 : 1 ≤ w.w809109 := w451795.one_le
  have w798550 : w.w809109 ≤ sc.T := (le_self_pow₀ w336675 (by norm_num : (10 : ℕ) ≠ 0)).trans w881279
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.v072991 1).index_nonempty
    exact_mod_cast this
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := w451795.card_le.trans w798550
  have w094685 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast w201026
    linarith
  obtain ⟨π, w301980, w381439, w130830⟩ := w020183.w571994 w p₀ hsplit R w221876 τ₀ τ₁
  have w241969 : 1 ≤ w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ w336675) (one_le_pow₀ w094685)
  have hV1 : 1 ≤ w.w809109 ^ 4 * (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ w336675) w241969
  have w376869 : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this w110546) w195375
  have w706041 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ w460012
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.w809109 ^ 4 * (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w706041 hV1) w376869
  have w669733 := w020183.w370132 (T := sc.T) (β := g.β) (Y := sc.Y) (w809109 := w.w809109)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) w879478 w195375 w722820 w336675 w798550 w094685 hq₀ w110546 w958299 w201026 w517172 (by omega) w046396
  obtain ⟨e, R', B₀, he1, w513716, w513282, hdvd, w815779, huX, w447747, w221249, hSB, w328243⟩ :=
    w020183.w276046 p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) w221876 w857782 hq₀ hX1 (by positivity) hV1 w110546 w195375 w669733
  have : NeZero B₀ := ⟨w513282.ne'⟩
  have : NeZero R' := ⟨w513716.ne'⟩
  have w406998 : w.w809109 ^ 4 * (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ w815779
    calc w.w809109 ^ 4 * (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.w809109 ^ 4 * (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, w305340, w415612, w875819, w495959, w297803, w967377, w270305, hGH, -⟩ :=
    w883580.Field.w865716.w264918 (b := w.v072991 1) (c := w.w809109) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) w451795 he1 w241969 w301980 w406998 w221249 hdvd (fun _ : w131897 => ()) (v724198.w307206 ())
  have w692025 : 1 ≤ G.n := w875819 ▸ w221876
  have w832281 : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [w865716.M, w305340, w415612, w875819, w297803, Nat.sub_zero]
  have w903535 : G.w005243 = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [w865716.w005243, w305340, w415612, w875819, w967377]
  have w222931 : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [w865716.u, w305340, w415612]
  have w296581 : G.M 0 ≤ N₀ * u := w832281 ▸ hSB
  have w753772 : ∀ k, G.w990750 k ≤ G.M 0 := w020183.w959331 G w692025
  have w795398 : ∀ k, G.M k ≤ G.M 0 := w020183.w167667 G
  have w241733 : ∀ k, G.B₀ ≤ G.w990750 k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have w455501 : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have w649149 : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [w832281]
  have w427851 : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [w649149]; exact w328243
  have w504944 : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast w296581
  have w388762 : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le w110546 w195375
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [w504944]
    have w911673 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [w911673, w427851, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.w005243 : ℕ) : ℝ) := by rw [w903535]
  have w481077 : ((G.w005243 : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, w297803]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) w221249
  have w033055 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.w005243 : ℕ) : ℝ) := hQR ▸ w447747
  have w481448 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le w195375 w460012
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this w110546) w195375
  have w414347 : 0 ≤ sc.Y ^ sc.n := by positivity
  have w683598 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ w195375 (by omega)) (pow_le_pow_right₀ w857782 (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, w934672]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ w481448 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := w033055.trans w481077
  have w910240 : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have w190203 : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.w892916 h1
      exact_mod_cast this
    refine ⟨w683598.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans w296581
      exact_mod_cast this
    have h4 := Real.log_le_log w190203 h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans w463900
  have w014993 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := w020183.w551011 w195375 w404670.le (by omega)
  have w096465 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le w195375 (w857782.trans w553500)
  obtain ⟨w453387, w666073, w410528, w737467, w005553⟩ := w020183.w516911 (a := a) (cH := cH) (aH := aH) (c := c)
    w879478 w874779 hΛ w934672 (by omega) (by omega) (by omega)
  let w688360 : w816080 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.w694196, sc.w098468, sc.w746105, sc.w487912, w453387, by positivity, w666073, by positivity, w410528, w737467⟩
  have hee : sc.e ≤ (sc.T ^ (20 * w189078))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  obtain ⟨w021038, w501065, w744653, w460154⟩ := w020183.w767409 (G := sc.G) (e := sc.e) (w189078 := w189078) (w396367 := w396367)
    (c := c) w879478 w874779 hΛ sc.w935568 sc.w126749 sc.w659948 hee (by omega) (by omega) (by omega) (by omega)
  let sc' : w816080 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * w189078))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ w396367), sc.lo,
    sc.Y, sc.w694196, sc.w098468, sc.w746105.trans w787238, sc.w487912.trans w787238, w021038, by positivity, w501065, by positivity,
    w744653, w460154⟩
  have w217429 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← w934672]; exact pow_le_pow_right₀ w857782 (by omega)
  have w643445 : w.w819806 cH w688360 g (sc.T ^ a) := by
    have w000859 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, w934672]
        _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
    exact ⟨⟨hK.trans w553500, w491383.trans w553500, w217429.trans w874779, w000859.trans hlo, w000859.trans hΛ, w895748,
      w020183.w601877 w223238 (inv_anti₀ (by positivity) w217429), w594193⟩,
      w178017.w183439.mono w (inv_anti₀ (by positivity) w217429) w593843, w881279.trans w553500⟩
  have w513829 : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.w514595 w688360 τ' q (w151962.S r τ').w321324) := by
    intro q _ τ' r h1 h2
    exact hF w τ' w688360 g (sc.T ^ a) w553500 le_rfl w643445 (pow_le_pow_right₀ w096465 (by omega))
      (inv_anti₀ (by positivity) (w217429.trans w874779)) le_rfl _ q (v088177.w984150 _ (w151962.w079639 r τ'))
      (v088177.w744601 _) (v088177.w269961 _) h1 h2
  have w624311 : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.w990750 k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.w990750 k : ℕ) ≤ sc.T := fun k => w910240 _ (w241733 k) (w753772 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => w910240 _ (w455501 k) (w795398 k)
  let w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.w990750 k) sc'.n (w151962.S r τ').w321324
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (w513829 (G.w990750 k) τ' r (w624311 k).1 (w624311 k).2)).tow223076
  let w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.M k) sc'.n (w151962.S r τ').w321324
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (w513829 (G.M k) τ' r (hMk k).1 (hMk k).2)).tow223076
  have w404728 : g.β ≠ 0 := w814361.ne'
  obtain ⟨w361111, w661920, w686395, w034404, w934305, w533514, w915667, w006636, w742115, w500541⟩ :=
    w020183.w555045 (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (w809109 := w.w809109)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (w396367 := w396367) (w189078 := w189078) (c := c) w879478 w195375 w110546 w958299 w336675
      w798550 w221876 hRT w722820 (hlo.trans w972640.1) sc.w098468 sc.w746105 ha w934672 w223204 (by omega) (by omega)
  have w272835 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have w092362 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact w020183.w551011 w195375 w404670.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := w548478 _ (by omega)
  have w643537 : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [w875819]
  have w971392 : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ w481448
  have w927355 : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ w815779
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have w652479 : w386538 c₁ sc' g (sc.T ^ 20) := ⟨hK.trans w787238, w491383.trans w787238, w272835.trans w874779, w092362.trans hlo,
    w092362.trans hΛ, w895748, w020183.w601877 w223238 (inv_anti₀ (by positivity) w272835), w594193⟩
  have w222996 : G.w077896 w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { w654594 := ⟨⟨⟨by
          show (sc.T ^ (20 * w189078))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)), le_rfl⟩, w652479⟩,
        w652479, w178017.w183439.mono w (inv_anti₀ (by positivity) w272835) w593843, w881279.trans w787238⟩
      w003953 := w305340.symm
      w727326 := by
        intro k hk
        rw [w875819, w270305]
        exact w381439 k (w875819 ▸ hk)
      w993878 := by rw [w305340]; exact hq₀.trans w787238
      w804391 := w875819 ▸ w201026
      card_le := by rw [w643537]; exact w361111
      w990192 := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [w222931]
        refine le_trans ?_ w815779
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ w460012 (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      w432583 := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [w643537, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ w814361, w222931]
        exact w927355
      w059889 := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.w005243 : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have w768970 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.w694196 P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.w005243 : ℕ) : ℝ) := by
          refine le_trans ?_ w033055
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have w307765 : (0 : ℝ) < ((G.w005243 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.w005243)
        rw [w643537, div_le_iff₀ w307765]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      w627466 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.w005243 : ℕ) : ℝ)
        refine le_trans ?_ w033055
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 w414347) (pow_le_pow_right₀ w481448 (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact w020183.w870655 G w879478 (by rw [w643537]; exact hRT) (by positivity) w296581
          (by exact_mod_cast w481077) w463900
      w694187 := by positivity
      share := by rw [w643537]; exact w661920
      w880505 := by rw [w643537]; exact w686395
      w001496 := one_le_pow₀ w096465
      w198360 := w934305
      w137594 := by rw [w643537]; exact le_max_of_le_right w533514
      w372963 := by rw [w643537]; exact w034404
      w241515 := by rw [w643537]; exact le_max_of_le_right w915667 }
  have w601803 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * w189078))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
  have w779249 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ w396367) :=
    le_max_of_le_right (w005553.trans (pow_le_pow_right₀ w813904 (by omega)))
  have w441161 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast w455501 0
      refine le_trans ?_ (w033055.trans (w481077.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ w814361]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.w514595 sc' τ' (G.M 0) (w151962.S R τ').w321324, J'.Y = (w473444 G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := w178017.w514595.v746314 w (sc' := sc')
      (Classical.choice (w513829 (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl w787238 w601803 w779249 le_rfl w441161
    obtain ⟨J₂, w328581⟩ := w178017.w514595.w763895 w J₁ (by rw [w875819])
    exact ⟨J₂, w328581.trans hJ₁⟩
  choose J' w718391 using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [w495959]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have w376869 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ w857782
    linarith
  refine ⟨sc', G, w875819, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, w611616, w473444,
    w222996, w305340, w296581, ?_, ?_, rfl, by rw [w495959]; exact Nat.le_ceil _, hN2, w313674 20 (by omega), w500541,
    by positivity, by rw [w643537]; exact w006636, w742115, inv_anti₀ (by positivity) (w313674 40 (by omega)),
    rfl, rfl, rfl, rfl, w787238, hee, le_max_left _ _, w665466, w441161, ?_, ?_, ⟨J', w718391⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ w814361]
    linarith only [w427851]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have w477261 : Ideal.span {G.v641011, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [w865716.v641011, w865716.v911147, w865716.s, w865716.S, w305340, w415612, w875819, w270305, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos w110546).ne', Real.rpow_natCast]
      rw [w477261, hA]
      exact_mod_cast w130830 e he1
    · have w147230 : w.w809109 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) w798550 2
      have w459706 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
      have w595136 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.w809109 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [w388762]
  · intro r k τ' X hX
    exact w178017.w514595.w847700 w (Classical.choice (w513829 (G.w990750 k) τ' r (w624311 k).1 (w624311 k).2)) hX
  · intro Γ Z w512847 hH r k τ' X hX
    rw [w044525]
    exact w178017.w514595.w817524 w (Classical.choice (w513829 (G.M k) τ' r (hMk k).1 (hMk k).2)) w798550 hX w512847 hH

end w883580.Field.v690086
