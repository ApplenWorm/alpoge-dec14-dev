module
public import P.M98476
public import P.M64671
public import P.M47688
public import P.M75239
public import P.M41656
public import P.M44868
public import P.M34954
public import P.M05796
public import P.M25131
public import P.M08964
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w968786
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

theorem w120621 {X Y Λ G M : ℝ} (w966046 : 0 ≤ X) (w597482 : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (w099323 : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have w437587 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) w437587
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero w437587 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem w061058 {T β w056814 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (w847779 : 0 ≤ w056814)
    (w158036 : w056814 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + w056814 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, w190548, -, hε, -, -, h1, -⟩ :=
    _root_.w883580.w765895.w840249 (hi := β * T ^ 2) hc hT hβ w847779 w158036 he0 he le_rfl hk
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w814361 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have w532320 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ w532320 (by positivity)]
    have w006114 : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (w006114.trans hk) w814361.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

open Classical in
theorem w585193 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    0 ≤ w696289.w056814 ∧ 0 ≤ w696289.w056814 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + w696289.w056814 * sc.G + (B + w696289.w056814 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + w696289.w056814 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, w874779, -, w613119, -⟩, -⟩ := w080981
  have hT := hI.hT
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w750881 : 200 ≤ c := by omega
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w847779 : 0 ≤ w696289.w056814 := g.w751549.le.trans w696289.w163821
  have hG : sc.T ≤ sc.G := sc.w935568
  have w736210 : 0 ≤ sc.G := by linarith
  have w467323 : 0 ≤ w696289.w056814 * sc.G := mul_nonneg w847779 w736210
  have w221876 : 0 ≤ R := le_trans (by positivity) hI.w065041
  have w809222 := hI.hk
  have hB0 : 0 ≤ B := (w.w488754 (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have w056032 : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ w857782
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w155203 : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans w613119
  have w171548 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le w195375
  have w011884 : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ w404670.le w171548 187).trans (w155203 187 (by omega))
  have he0 := sc.w126749
  have he1 : sc.e ≤ 1 := sc.w174030.trans ((div_le_one w404670).mpr w857782)
  refine ⟨w847779, w467323, w221876, hB0, w056032, _root_.w883580.w765895.w171861 hT (Nat.cast_nonneg k) w077616 w011884, ?_,
    w061058 w750881 hT w874779 w847779 w696289.w288613 he0 he w056032⟩
  have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have w966046 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have w096747 : 0 ≤ 2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have w597482 : 0 ≤ ((k : ℝ) + 2) * (2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) w096747
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (w155203 10 (by omega))
  have w528228 : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ w736210 (le_div_self w736210 he0 he1) 20).trans sc.w659948
  have w099323 : 2 * (((k : ℝ) + 2) * (2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have w053627 : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ w857782
      linarith
    have w660186 : 2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : w696289.w056814 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right w696289.w288613 w736210
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have w643135 : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ w195375 (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos w404670 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w053627 w660186 w096747 (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left w643135 w736210
  have w749115 := w120621 w966046 w597482 hI.hΛ h4 w528228 (w155203 1280 (by omega)) w099323
  have hsum : ((k : ℝ) + 2) * (R + w696289.w056814 * sc.G + (B + w696289.w056814 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (w696289.w056814 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact w749115

end w883580.Field.v690086.w968786

namespace w883580.Field.v690086.w429198
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

open Classical in
theorem w333701 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    ∀ u : 𝓞 L, (∀ v, w696289.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : w131897 → 𝓞 L, Loc V₀ → v780494 (fun o => V₀ o ≠ w696289.V none o + u * w696289.V (some (.inr w696289.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.w937997 sc w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (w696289.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.v565840.v892529 ((((w696289.τ • u : 𝓞 L)) : L), 1)).w219048) (w696289.w056814.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu w225177 V₀ w846249 w036344 x hx
  obtain ⟨w847779, w467323, w221876, hB0, w056032, w531659, hΛ, hnum⟩ := w968786.w585193 hc w080981 w696289 hk hI
  have hT := hI.hT
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w437587 : 0 < sc.ω.Λ := sc.ω.w077387
  obtain ⟨hx0, hxA, w755455⟩ := w178017.w368128 w sc w696289.w321324 hx w847779
  have w203463 : (w696289.w056814.toNNReal • w696289.a) = w696289.b := by
    funext i m μ
    rfl
  have w412772 : sc.ω.w953472 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => w696289.V (some γ)) →
      dist (w.v040221 P (w696289.w056814.toNNReal • x)) (w.v886128.v896483 P sc.n w696289.b E') ≤ w696289.w056814 * sc.e := by
    rw [← w203463]
    exact w755455
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ w857782 (by norm_num)
    have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 w579870
    linarith only [h2, h3, h4, w056032]
  have w573381 : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.w953472 (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.w293067 P 1 (w696289.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have w713276 : w696289.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((w696289.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((w696289.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((w696289.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((w696289.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, w019716.w871783, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have w767044 := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((w696289.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((w696289.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, w767044, ha0, mul_nonneg w767044 ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [w767044] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add w225177 (hI.w463900 v)
        _ = 2 * sc.T ^ 2 := by ring
    refine v052466.w953472.mono _ (w817294 w hI.hω w713276 (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.w061684 (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have w264725 := v052466.w600634 sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.w293067 P 1 (w696289.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) w573381
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w264725
  have w099518 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ w437587.le
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, w532320, mul_nonneg w532320 (sq_nonneg sc.T), sq_nonneg sc.T]
  have w422952 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) w437587.le)
  have w968356 : sc.ω.w953472 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.w293067 P 1 (w696289.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    v052466.w953472.mono _ (v052466.w953472.v873474 _ hI.w968356 w264725) (by linarith only [w099518]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have w833458 := fun v => v052466.w953472.mono _ (hI.w833458 v) w422952 fun P _ hP => hP
  have w423081 := w596095 w (T := sc.T ^ 2) (w139207 := g.β * sc.T ^ 2)
    (e := w696289.w056814 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + w696289.w056814 * sc.G) (B := B + w696289.w056814 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (w535294 := 1 / 10) (one_le_pow₀ w857782) (fun P hP => (hI.hn P hP).trans w414016)
    w696289.j w696289.τ (hI.hcard.trans w414016) w696289.b hI.hb (le_trans (by norm_num) hI.w342570) hI.w536209 hI.hsupp hI.w884369 hI.hint
    hI.hk hI.w328243 hI.heq w696289.V hI.hV hI.hω (hI.w916902.trans w414016) hI.w058702 cN hI.hc hI.w463900 u hu w225177 w968356 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) w467323) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) w467323) w833458 w846249 w036344 (by linarith only [sc.w282656]) hx0
    (w178017.v090508.mono w hxA (le_add_of_nonneg_left w221876) (le_add_of_nonneg_left hB0) le_rfl) w412772 w531659
    (by linarith only [sc.w282656]) (le_trans (mul_le_mul_of_nonneg_left hI.w727537 (by positivity)) hI.w052836) hΛ
  exact w423081.trans hnum

open Classical in
theorem w160108 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (w080981 : w.w451918 c sc g)
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : w904492.v999155 w.W.M k} {R B : ℝ}
    (hI : w450954 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B w696289.j w696289.τ w696289.b k w696289.V cN D) :
    ∀ x : w.W.M.F,
    w.w937997 sc (w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, w696289.τ) (some (.inr w696289.j), w696289.τ)) w696289.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.v565840.v892529 (1, 0)).w219048) (w696289.w056814.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨w847779, w467323, w221876, hB0, -, w531659, hΛ, hnum⟩ := w968786.w585193 hc w080981 w696289 hk hI
  have hT := hI.hT
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w414016 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w437587 : 0 < sc.ω.Λ := sc.ω.w077387
  obtain ⟨hx0, hxA, w755455⟩ := w178017.w368128 w sc (fun i => w696289.w321324 _) hx w847779
  have w203463 : (w696289.w056814.toNNReal •
      (w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, w696289.τ) (some (.inr w696289.j), w696289.τ))) =
      w696289.b ∘ Equiv.swap (none, w696289.τ) (some (.inr w696289.j), w696289.τ) := by
    have w221939 : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, w696289.τ)
        (some (Sum.inr w696289.j), w696289.τ) = Equiv.swap (none, w696289.τ) (some (Sum.inr w696289.j), w696289.τ) := by
      convert rfl
    rw [w221939]
    funext i m μ
    rfl
  have w412772 : sc.ω.w953472 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E' w696289.V →
      dist (w.v040221 P (w696289.w056814.toNNReal • x))
        (w.v886128.v896483 P sc.n (w696289.b ∘ Equiv.swap (none, w696289.τ) (some (.inr w696289.j), w696289.τ)) E') ≤ w696289.w056814 * sc.e := by
    rw [← w203463]
    refine v052466.w953472.mono _ w755455 le_rfl fun P _ hP E' w745764 => hP E' ⟨w745764.1, fun α τ' => ?_⟩
    exact (w745764.2 α τ').trans (by linarith only [sc.w282656])
  have w422952 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) w437587.le)
  have w968356 := v052466.w953472.mono _ hI.w968356 w422952 fun P _ hP => hP
  have w833458 := fun v => v052466.w953472.mono _ (hI.w833458 v) w422952 fun P _ hP => hP
  have w423081 := w753072 w (T := sc.T ^ 2) (w139207 := g.β * sc.T ^ 2)
    (e := w696289.w056814 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + w696289.w056814 * sc.G) (B := B + w696289.w056814 * sc.G)
    (w535294 := 1 / 10) (one_le_pow₀ w857782) (fun P hP => (hI.hn P hP).trans w414016)
    w696289.j w696289.τ (hI.hcard.trans w414016) w696289.b hI.hb (le_trans (by norm_num) hI.w342570) hI.w536209 hI.hsupp hI.w884369 hI.hint
    hI.hk hI.w328243 hI.heq w696289.V hI.hV hI.hω (hI.w916902.trans w414016) hI.w058702 cN hI.hc hI.w463900 w968356 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) w467323) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) w467323) w833458 hx0
    (w178017.v090508.mono w hxA (le_add_of_nonneg_left w221876) (le_add_of_nonneg_left hB0) le_rfl) w412772 w531659
    (by linarith only [sc.w282656]) (le_trans (mul_le_mul_of_nonneg_left hI.w727537 (by positivity)) hI.w052836) hΛ
  exact w423081.trans hnum

end w883580.Field.v690086.w429198
