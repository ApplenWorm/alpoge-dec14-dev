module
public import P.M83297
public import P.M54917
public import P.M02106
public import P.M44876
public import P.M35498
public import P.M48304

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

namespace w795691

theorem w630574 {τ L L' : ℝ} (hτ : 0 ≤ τ) (w257914 : L ≤ L') : w176568 τ L ≤ w176568 τ L' := by
  unfold w176568
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left w257914 hτ]

theorem w011025 {T c D q Ω w283858 h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (w251034 : c ≤ T) (w631676 : 1 ≤ w283858)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (w976298 : T ^ 50 * w283858 ≤ Ω)
    (w196467 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + w283858) / D + w283858 / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w238474 : 0 < T ^ 45 := pow_pos w404670 45
  have w560937 : 0 < T ^ 40 := pow_pos w404670 40
  have w502008 : 0 < T ^ 50 := pow_pos w404670 50
  have w286259 : 0 < Ω := lt_of_lt_of_le (by positivity) w976298
  have w190203 : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le w560937 hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ w190203, inv_mul_eq_div, le_div_iff₀ w238474]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ w857782 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have w699076 : w283858 ≤ Ω := by
    have : w283858 ≤ T ^ 50 * w283858 := le_mul_of_one_le_left (by linarith) (one_le_pow₀ w857782)
    linarith
  have e2 : T * (Ω + w283858) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ w238474]
    have a : T * (Ω + w283858) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + w283858 ≤ 2 * Ω by linarith) (pow_pos w404670 46).le
      linarith [show T * (Ω + w283858) * T ^ 45 = (Ω + w283858) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) w857782, pow_succ T 3]
      nlinarith [pow_pos w404670 46]
    have c := mul_le_mul_of_nonneg_left b w286259.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have w694113 : w283858 / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ w286259, inv_mul_eq_div, le_div_iff₀ w238474]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ w857782 (by norm_num)
    nlinarith
  have w377287 : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) w251034 5
  have hs : 0 ≤ T * D / q + T * (Ω + w283858) / D + w283858 / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + w283858) / D + w283858 / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + w283858) / D + w283858 / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end w795691

open w795691

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w822781 (ST : w621322 w sc g w501155 S hi q J p s cS) (hc : w.w809109 ≤ sc.T)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (w523401 : p.1.ι π = 0) (w452736 : π ≠ 0) (w651083 : NumberField.house (π : L) ≤ sc.T)
    (w290002 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (w577662 : 𝔫 ≠ ⊥) (w761613 : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (w225238 : ∀ α, 1 ≤ Ω α)
    (w976298 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (w196467 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {w052507 : σ → Type} [∀ α, Fintype (w052507 α)] [∀ α, Nonempty (w052507 α)] [∀ α, DecidableEq (w052507 α)]
    (w573381 : ∀ α, Real.log (Fintype.card (w052507 α)) ≤ z)
    (X : w131897 → ∀ α, w778835 w.D (q α)) (Rx : w131897 → ∀ α, w052507 α) (G : w131897 → ST.w673210)
    (Y₀ : w131897 → ∀ α, w778835 w.D (ST.D α)) (X'' : w131897 → ∀ α, w778835 w.D (q α))
    (hU : w369767 (v908891 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - w909024 (w.v072991 w501155) (q α) (π * w136914 (w.v072991 w501155) (Y₀ ω α))) :
    (w.v485645 p).b (w.v377735 J fun α ω => X ω α)
        ((w.v485645 p).v885041 (w392675 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          w733106 ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.w454187.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.v485645 p).b (w.v377735 J fun α ω => X ω α)
        ((w.v485645 p).v885041 ((w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (fun o => X o α) ω), w847494 (Ω α) (X ω α), Rx ω α))) ⊞₂
          w733106 ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.v072991 w501155 with w860044
  have hb : w358406 b w.w809109 := w.w949725.w451471 w501155
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set w283858 : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with w201026
  have w631676 : 1 ≤ w283858 := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => w577662 (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have w721042 : w369767 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := w357961.w080701.w063112.w812984 hU
  have hG : w369767 G := w357961.w080701.w063112.w949131 hU
  have w072843 : ∀ α, w369767 (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    w357961.w080701.w063112.w812984
      (((w834876 (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp w721042).1 α)
  let e : (∀ α, (w778835 w.D (q α) × w778835 w.D (ST.D α)) × w052507 α) ≃
      (∀ α, w778835 w.D (q α)) × (∀ α, w778835 w.D (ST.D α) × w052507 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - w909024 b (q α) (π * w136914 b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + w909024 b (q α) (π * w136914 b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have w651203 : w369767 fun ω α => X ω α := by
    have h2 := w357961.w080701.w063112.w523873 w721042 e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        v908891 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, v908891, hX, b]
    rw [h3] at h2
    exact w357961.w080701.w063112.w812984 h2
  have w111153 : ∀ α, w369767 fun ω => X ω α := fun α => ((w834876 (E := fun α ω => X ω α)).mp w651203).1 α
  have w144612 : ∀ α, ∃ (C : w131897 → ℕ) (Y' : w131897 → w778835 w.D (ST.D α)),
      w704569 C (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      w704569 Y' (v908891 (fun ω => X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      w704569 (fun ω => Y₀ ω α) (v908891 (fun ω => X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α))) Y') ∧
      w369767 (v908891 (fun ω => X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α))) Y') ∧
      ∃ (f : w778835 w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × w778835 w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × w778835 w.D (ST.D α) → w778835 w.D (q α) × ℕ),
        v780494 (fun ω => f (X'' ω α, C ω) ≠ (w831230 b 𝔫 (Ω α) (X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α))), Y' ω)) ≤
          10 * w.w809109 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + w283858) / ST.D α + w283858 / Ω α) ∧
        v780494 (fun ω => g (w831230 b 𝔫 (Ω α) (X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.w809109 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + w283858) / ST.D α + w283858 / Ω α) :=
    fun α => w211928 hb w452736 w577662 w761613 le_rfl w631676 w651083 w290002 (w225238 α) (w072843 α)
  choose C Y' hCf w690237 w546165 w031040 w157515 cf cg hcf hcg using w144612
  have hτ : ∀ α, 10 * w.w809109 ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + w283858) / ST.D α + w283858 / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    w011025 hT hb.one_le hc w631676
      ((pow_le_pow_right₀ w857782 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.w712866)) (ST.w261954 α) (Nat.cast_pos.mpr (NeZero.pos _)) (w976298 α) (w196467 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have w551961 : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have w348293 : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have w221092 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.w261954 α
    have w420040 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ w857782).trans ST.w712866
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782) w420040) (one_le_pow₀ w857782)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (w348293 α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have w579870 : 0 ≤ d := by positivity
  have w563214 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have w968893 : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have w463900 : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (w348293 α) (w221092 α)
    have a' := mul_le_mul_of_nonneg_left a w579870
    linarith [hq α]
  let w537404 : ∀ α, w131897 → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (w136914 b (X ω α)), w847494 (Ω α) (X ω α))
  have hφ : ∀ α, dist (w851296 w.W (v908891 (fun ω => X'' ω α) (C α))) (w851296 w.W (v908891 (w537404 α) (Y' α))) ≤
      2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := w574228 w.W b 𝔫 π (w072843 α) (C α) (Y' α) (hCf α) (w546165 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have w667551 : w537404 α = fun ω => (Ideal.Quotient.mk 𝔫 (w136914 b (X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α)))),
        w847494 (Ω α) (X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α)))) := by
      funext ω; simp only [w537404, hX, b]
    rw [w667551]
    refine hcd.trans (mul_le_mul_of_nonneg_left (w630574 w551961 (w463900 α)) (by norm_num))
  have w138836 : w.v377735 ST.w196975 (fun α ω => X ω α) = w.v377735 J (fun α ω => X ω α) := by
    simp only [w178017.v377735, ST.w524077]
  have w604618 : w.w664843 J (fun _ => 1) (fun α ω => X ω α) = w.v377735 J (fun α ω => X ω α) := by
    simp only [w178017.w664843, w178017.v377735, one_smul]
  have hy0 : w521195 (w.v377735 J (fun α ω => X ω α)) := w604618 ▸ w.w924028 J (fun _ => 1) w651203
  have hy : v050344 (fun ω α => X ω α) (w.v377735 J (fun α ω => X ω α)) := w604618 ▸ w.w571911 J (fun _ => 1) w651203
  have w254702 : w225675 (w.v377735 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    w162635 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => X ω α) w651203
  have w116903 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.w454187.e * sc.T := by
    rw [ST.e'']; positivity
  have w120835 : w.w809109 ≤ ST.w454187.T := by rw [ST.w491744.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.w454187.e * sc.T) ≤
      w530770 (w.v377735 J (fun α ω => X ω α)) (w851296 w.W (C α)) := by
    intro α
    have w820612 : Loc (C α) := (w072843 α).1.w966344 (hCf α)
    have hH : H (C α) ≤ ST.w454187.T := by
      have a1 := w899499 (w072843 α).1 (hCf α)
      have a2 := (w072843 α).H
      rw [a2] at a1
      rw [ST.w491744.2.2.2.2]
      have a3 : Real.log (Fintype.card (w778835 w.D (q α) × w778835 w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (w480655 α).ne') (pow_ne_zero _ (w348293 α).ne'), Real.log_pow, Real.log_pow]
      have := w463900 α
      linarith
    have := w.w230320 ST.w196975 w120835 (fun α ω => X ω α) w111153 (C α) w820612 hH
    rw [w138836, ST.w491744.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (w424864 ST s₀).2 G hG
  have hI : w595660 w.tov166225 := w448696 w.tov166225
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - w909024 b (q α) (π * w136914 b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, w369767 (v908891 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact w157515 α
  have w217373 : ∀ α, w704569 (v908891 (fun ω => X ω α) (Y' α)) (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], w546165 α ω ω' ?_⟩
    simp only [v908891, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have w202983 : ∀ α, w704569 (v908891 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (v908891 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := w031040 α ω ω' (by
      simp only [v908891, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + w909024 b (q α) (π * w136914 b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + w909024 b (q α) (π * w136914 b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have w736808 : ∀ α, w704569 (w537404 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [w537404] at h ⊢
    simp only [h]
  have key := w055448 hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C w537404 G hU hCf w690237 hXY w217373 w202983 w736808 hφ hy0 hy w116903 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have w257099 : w392675 w.W (fun α => v908891 (w537404 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (fun o => X o α) ω), w847494 (Ω α) (X ω α), Rx ω α)) := by
    unfold w392675
    congr 1; funext α; congr 1
    exact w715882 (fun ω ω' h => by simp only [v908891, w537404, Prod.mk.injEq, w178017.w623945, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [v908891, w537404, Prod.mk.injEq, w178017.w623945, b] at h ⊢; tauto)
  rw [w257099] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right w254702 hK
  linarith

end w883580.Field.v690086
