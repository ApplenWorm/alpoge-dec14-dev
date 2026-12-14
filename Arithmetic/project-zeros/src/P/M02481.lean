module

public import P.M00699
public import P.M67811
public import P.M97561
public import P.M95884
public import P.M43701
public import P.M52460
public import P.M16642

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w287308 {G M n δ δ₁ ce η e₀ L w219439 : ℝ} (w736210 : 0 ≤ G) (w121071 : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (w285842 : w219439 = Real.sqrt n) (hδ : 0 ≤ δ) (w189869 : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (w278894 : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * w219439) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst w285842
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt w736210).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt w121071
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have w055743 : 0 ≤ e₀ + L := by linarith
  have w146387 : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have w227885 : r ≤ r ^ 2 := by nlinarith
  have w367731 : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul w227885 hpp (by linarith) (by nlinarith)]
  have w688879 : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have w456038 : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left w688879 hu0
  have w475049 : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp w055743
  have w303567 : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left w367731 hu0
  have w824431 : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left w146387 w055743
  have w353047 : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left w688879 (by linarith)
  have w629055 : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, w456038, w475049, w303567, w824431, w353047, w629055]

set_option maxHeartbeats 800000 in
theorem w253996 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : w889322 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ w743383 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    v542217 v R D o → w648824.w974681 sc (w858600 h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, w551197 w sc (2 ^ e₃) (w858600 h η P α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 v (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → v974137 v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (v568754 w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨w833587, C₁, hsup⟩ := w954998 hH
  obtain ⟨w956120, C₂, -, -, w156420⟩ := w647929 hH
  obtain ⟨w879939, w890221⟩ := v468098.w796934
  obtain ⟨w725936, w828552⟩ := w707852 (max w879939 8)
  refine ⟨max w833587 (max w956120 w725936), max (max w879939 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, w344415⟩ := w156420 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, w874173⟩ := w828552 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS w721042 w315701 w221876 w199998 hD0 w706330 w116903 w939206
    hmn w675488 w522544 hδ1 w189869 w375702 hP w775088 w726839 w974735 w437587 w166211 w848723 w400071 w245098 w166399 he'' w657332
  have hS1 : w456370 ce c₁ C₁ B x w743383 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : w456370 ce c₂ C₂ B x w743383 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have w578794 : w456370 ce c₃ (max w879939 8) B x w743383 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨w889606, w064481, w414016, w352372, w726002, -, w080981, w032394, w671688, w112154⟩ := w874173 hx w578794
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hS.step.ge
  have w423507 : 0 < Θ := by linarith
  have w101576 : w743383 ≤ Θ := hS.w183412
  have w458178 : 0 < η := hS.w890138
  have w387727 : η ≤ 1 / 10000 := hS.step.w536597
  have w289208 : Θ⁻¹ ≤ η := (inv_le_comm₀ w458178 w423507).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w717674 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have w311977 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have w154330 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 w414016
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w450995 : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have w725133 : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.w731378, mul_le_mul_of_nonneg_right w450995 w565757,
      mul_le_mul_of_nonneg_left w154330 (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have w146394 : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.w370372, mul_le_mul_of_nonneg_left w146394 (by positivity : (0 : ℝ) ≤ sc.n)]
  have w857012 : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have w846707 : 0 < t := Real.rpow_pos_of_pos w404670 _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul w404670.le]; congr 1; ring
  have w923935 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right w879939 8)).ne').trans w671688
  have w284934 : 100 ≤ t := by linarith
  have w038255 : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ w038255 hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have w117673 : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have w421401 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have w342257 : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w284934 w846707.le
  have w000344 : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right w342257 w846707.le, mul_le_mul_of_nonneg_left w284934 w846707.le]
  have w607438 : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left w284934 (pow_nonneg w846707.le 100)]
  have w237627 := hmono 101 100000 (by norm_num)
  have w578171 := hmono 2 100 (by norm_num)
  have w601623 := hmono 3 100 (by norm_num)
  have w798364 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [w421401]; exact hmono 100 100000 (by norm_num)
  have w717338 : Θ ≤ sc.T := by linarith
  rw [hA] at w721042 w315701
  have w142899 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left w142899 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have w613851 : sc.e ≤ (sc.T ^ w879939)⁻¹ :=
    w064481.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have w767853 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have w309750 : w332475 w sc h η m 0 (w771498.w355499 η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have w940100 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have w351634 : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have w893184 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left w351634 (Real.sqrt_nonneg (sc.n : ℝ))]
  have w682156 : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have w910857 : ∀ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ sc.n := fun α =>
    (w344415 (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have w796298 : ∀ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact w910857 α
  have w908310 : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have w630641 : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have w779590 : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ w166399
  have w100591 : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w657332) (Real.log_nonneg (by norm_num))
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w794563 : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ w746835] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) w746835
    rw [add_mul, div_mul_cancel₀ _ w746835.ne'] at this
    linarith [Real.log_two_lt_d9]
  have w071167 : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.w370372], by linarith⟩
  have hnorm : ∀ X, w369767 X → w225675 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← w865476 v X hX, w117673]
    have h1 := w920300.v599355.w855313.w626253 w221876 w116903 w775088
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have w159769 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have w131117 : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have w137885 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul w717674 (w675488.trans w101576) (by positivity) w423507.le
  obtain ⟨s, w039754⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [w039754]; exact Real.sqrt_nonneg _
  have w344415 : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [w039754, Real.sq_sqrt (by rw [w159769]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [w039754]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [w159769]; linarith)
  have w996282 : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [w344415, w159769]; linarith [mul_le_mul_of_nonneg_left w285456 w423507.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have w941848 : s ≤ sc.T := by linarith
  have w358275 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [w344415]; linarith
  have w813864 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) w404670) (mul_le_mul_of_nonneg_right w941848 w404670.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul w404670.ne' w404670.ne']; ring
  have w272635 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 w857782)
  have w433214 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have w739633 : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul w996282 (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left w285456 (sq_nonneg Θ), mul_le_mul_of_nonneg_left w285456 w423507.le]
  have w723327 : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ w423507.le w923935 3).trans (w601623.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := w433214.trans w723327
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) w112154
  have w868476 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) w284934 5
    have w911673 : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 w846707.le]
    have h7 := hmono 6 100 (by norm_num)
    have w450030 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left w857782 w404670.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left w450030 h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 w404670
  have w000959 : sc.T * u = 1 := mul_inv_cancel₀ w404670.ne'
  have w850548 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) w879478
  have w597373 : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have w079419 : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have w243522 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, w000959, one_mul]
  have w174728 : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, w000959, one_mul]
  have w551961 : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [w079419, ← w243522]; exact mul_le_mul_of_nonneg_right w597373 (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have w822509 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge w551961 hτ1 (by norm_num)
  have w220270 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left w850548 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have w886785 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have w438600 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ w886785 (Real.rpow_pos_of_pos w404670 _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact w174728
  have w472762 : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ w423507.le w923935 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left w284934 (pow_nonneg w846707.le 4)]
  have hκ : w001460 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold w001460
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have w265392 : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) w472762
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left w850548 hu0.le]
  have w262360 : 0 ≤ Λ * w001460 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg w437587 (by unfold w001460; exact Real.sqrt_nonneg _)
  have hL : Λ * w001460 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul w166211 hκ (by unfold w001460; exact Real.sqrt_nonneg _) w423507.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have w856139 : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg w404670.le, w117673]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at w400071
    exact w400071.trans (inv_anti₀ (by positivity) h2)
  have w868870 : e₀ + Λ * w001460 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have w278894 : 0 ≤ w648824.w729643 sc := by unfold w648824.w729643 w648824.v670591; positivity
  have hce : w648824.w729643 sc ≤ η := by
    have w728164 : w648824.w729643 sc ≤ w648824.v670591 sc 9 := by
      unfold w648824.w729643 w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have : w648824.v670591 sc 9 ≤ Θ ^ (max w879939 8) * w648824.v670591 sc 9 :=
      le_mul_of_one_le_left (by unfold w648824.v670591; positivity) (one_le_pow₀ (by linarith))
    linarith
  have w736210 : 0 ≤ ∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) :=
    Finset.sum_nonneg (fun α _ => w056741 _ _ _)
  have w121071 : ∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => w910857 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := w890221 (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (w413510 := h * sc.T ^ 2)
    (S₁ := sc.T) (w480636 := sc.T⁻¹) (w219439 := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v w889606 w613851 w309750 hP w940100 w351634 w682156 w796298 w767853 w908310 w630641 w779590 w100591 w071167 hQ w775088 w726839 hnorm w974735 w245098 w080981
    hs1 w941848 w358275 hX w868476
  have w702144 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 w404670).ne' w404670.ne']
    linarith
  have w795835 : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max w879939 8) := pow_le_pow_right₀ w857782 (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos w404670 7).le]
  have w930220 : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left w702144 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have w503016 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have w754179 : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have w004267 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; norm_num
    rw [w004267]
    linarith [mul_le_mul_of_nonneg_right w754179 (inv_nonneg.2 w404670.le)]
  have w200286 : Real.sqrt (w167189 sc (∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold w167189
    exact w287308 w736210 w121071 hσ1 hn1 rfl w522544 w189869 w375702 w278894 hce (by linarith) w848723 w262360 w868870
  obtain ⟨s', -⟩ := v568754.mono w930220 w433214 w503016 w200286 st
  exact ⟨s'⟩

end w920300.v468098.w167928
