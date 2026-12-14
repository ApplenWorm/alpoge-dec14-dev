module

public import P.M65327
public import P.M23067
public import P.M59365
public import P.M67785
public import P.M27595
public import P.M37621

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private def w864466 (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def w779059 (f : ℝ≥0 → ℝ≥0) (P : w189047) : w189047 := fun j k => f (P j k)

private theorem w852306 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : w189047) (h η : ℝ) :
    (w779059 f P).w321324 h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  simp only [w189047.w321324, w779059]; split_ifs <;> simp [hf]

private theorem w308058 {f : ℝ≥0 → ℝ≥0} (hf : w864466 f) {P : w189047} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.v364617 m k₀ k₁) : (w779059 f P).v364617 m k₀ k₁ := by
  obtain ⟨w029106, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k w713276 => hs j k fun h0 => w713276 ?_⟩
  · simp [w779059, hz j k hj, w029106]
  · simp [w779059, h0, w029106]

private theorem w220048 (θ : ℝ≥0) : w864466 fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem w736820 (θ : ℝ≥0) : w864466 fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem w150670 : w864466 fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem w743012 {g : ℝ≥0 → ℝ≥0} (hg : w864466 g) :
    w864466 fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def w268573 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem w946043 (x : ℝ) : 0 < w268573 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem w826707 (x : ℝ) : Real.exp x ≤ w268573 x := Nat.le_ceil _

private theorem w551763 (x : ℝ) : x ≤ Real.log (w268573 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast w946043 x)]
  exact w826707 x

private theorem w859469 {x : ℝ} (hx : 0 ≤ x) : (w268573 x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((w268573 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem w315183 {x : ℝ} (hx : 0 ≤ x) : Real.log (w268573 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast w946043 x)]
  exact w859469 hx

private theorem w936802 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem w643939 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem w801520 {c z S₁ w480636 θ : ℝ} (hcz : 1 ≤ c * z) (w569872 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ w480636) (w965683 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hδ
  have w643367 : 3 ≤ Real.log S₁ := w936802 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have w038255 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have w846707 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have w886000 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have w722182 : 0 < √2 := by positivity
  have w203211 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt w569872
  have w270896 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log w846707 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / w480636 ≤ S₁ := by
    rw [div_le_iff₀ w522544]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / w480636) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / w480636 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / w480636) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul w722182.ne' w846707.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) w886000 w722182.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have w137697 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg w846707.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have w161208 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have w225177 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := w643939
      linarith
    have w262360 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu w262360
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [w161208]; have := mul_le_mul_of_nonneg_left w225177 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have w694113 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have w033666 : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem w955419 {w : w883580.w178017} {sc : w816080} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : w551197 w sc n a) : (cast (congrArg (w551197 w sc n) e) ζ).tow889322 = ζ.tow889322 := by
  subst e; rfl

private theorem w257699 {w : w883580.w178017} {sc : w816080} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : w551197 w sc n a) (hζ : w648824.w464626 ζ) :
    w648824.w464626 (cast (congrArg (w551197 w sc n) e) ζ) := by
  subst e; exact hζ

theorem w560507 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (w391350 θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * w480636) (ε + o₁ sc),
        s'.y = w792382 θ q' s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w391350 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 θ q' _ hT _ hS hP w100591 hz w922698 hcz hr hR
    w569872 hD w908310 w884369 _ w015004 w456335 w663229 _ w985840 w379563 _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at w884369; linarith
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w154330 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]; have := Real.exp_one_lt_d9
    have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have w747106 : (10 : ℝ) ≤ sc.T := w754179.trans hT.1
    linarith
  have w345045 : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) w922698) hcz
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have w693152 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have w142431 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ w857782; have := (w985840 α).1
    nlinarith [w693152 α]
  have w539763 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [w693152 α]) (w402867 α)).trans (w142431 α)
  have w248707 : ∀ f, w864466 f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.w514595 sc n fun j μ => f ((P α).w321324 h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← w852306 hf.1 (P α) h η]; exact (hS _ (w308058 hf (hP α))).1 n h1 h2
  have w049990 : ∀ f, w864466 f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : w551197 w sc n (fun j μ => f ((P α).w321324 h η j μ)), w648824.w464626 ζ := by
    intro f hf α n _ h1 h2
    rw [← w852306 hf.1 (P α) h η]; exact (hS _ (w308058 hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : w551197 w sc (q α) ((w391350 θ P α).w321324 h η), w648824.w464626 ζ :=
    fun α => (hS _ (w308058 (w220048 θ) (hP α))).2 (q α) (w100591 α) (w142431 α)
  choose ζ' hζ' using hc'
  have w337014 : ∀ α, (w391350 θ P α).w321324 h η = fun j μ => min ((P α).w321324 h η j μ) θ :=
    fun α => w852306 (f := fun x => min x θ) (by simp) (P α) h η
  choose w791017 w446229 using fun α => w049990 _ (w736820 θ) α (q' α) (w379563 α) (w539763 α)
  choose w595952 w681382 using fun α => w049990 _ (w736820 θ) α (q α) (w100591 α) (w142431 α)
  choose w704485 w400598 using fun α => w049990 _ w150670 α (q α) (w100591 α) (w142431 α)
  choose w262807 w765011 using fun α =>
    w049990 _ (w743012 (w220048 θ)) α (q α) (w100591 α) (w142431 α)
  choose w772550 w809160 using fun α =>
    w049990 _ (w743012 (w736820 θ)) α (q α) (w100591 α) (w142431 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have w646646 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (w094685 α)) (by linarith))
  have w927017 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [w908310 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨w553413, hQf⟩ : ∃ w553413 : σ → ℕ, ∀ α, w553413 α = w268573 (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨w090999, w415064⟩ : ∃ w090999 : σ → ℕ, ∀ α, w090999 α = w268573 (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (w553413 α) := fun α => ⟨by rw [hQf]; exact (w946043 _).ne'⟩
  have : ∀ α, NeZero (w090999 α) := fun α => ⟨by rw [w415064]; exact (w946043 _).ne'⟩
  have w957931 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log w404670]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w553413 α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [w094685 α]), w957931]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ w268573 (M α) := w826707 _
  have w653440 : ∀ α, M α ≤ Real.log (w553413 α) := fun α => by rw [hQf]; exact w551763 _
  have w927484 : ∀ α, Real.log (w553413 α) ≤ M α + 1 := fun α => by rw [hQf]; exact w315183 (w646646 α)
  have hQ₂ : ∀ α, (w553413 α : ℝ) * sc.T ^ 10 ≤ w090999 α := fun α => by
    rw [hQf, w415064]
    calc (w268573 (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [w957931]; exact mul_le_mul_of_nonneg_right (w859469 (w646646 α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ w268573 (M α + 10 * Real.log sc.T + 1) := w826707 _
  have w406554 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (w090999 α) := fun α => by
    rw [w415064]; exact w551763 _
  have w817944 : ∀ α, Real.log (w090999 α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [w415064]; have := w315183 (x := M α + 10 * Real.log sc.T + 1) (by linarith [w646646 α])
    linarith
  have w328297 : ∀ α, lo ≤ Real.log (w553413 α) := fun α => (w927017 α).trans (w653440 α)
  have w109546 : ∀ α, Real.log (w553413 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [w927484 α, hMU α]
  have w900818 : ∀ α, lo ≤ Real.log (w090999 α) := fun α => by linarith [w927017 α, w406554 α]
  have w941211 : ∀ α, Real.log (w090999 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [w817944 α, hMU α]
  have w032394 : w648824.w729643 sc ≤ o₁ sc := by
    unfold w648824.w729643 o₁ w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w244091 : w648824.v670591 sc 3 ≤ o₁ sc := w032394
  have hn2 := w648824.w453285 (q := q) (q' := q') (Q := w553413) w456335 w663229 hT hcard s.ζ
    (fun α => cast (congrArg (w551197 w sc (q α)) (w337014 α)) (ζ' α)) w791017 w595952 s.good
    (fun α => w257699 (w337014 α) (ζ' α) (hζ' α)) w446229 w681382 w704485 w262807 w772550 w400598 w765011 w809160
    (fun α => (w985840 α).1) hQ (fun α => (w109546 α).trans w015004)
    (fun α => ⟨(hS _ (hP α)).1 (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w220048 θ) α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w736820 θ) α (w553413 α) (w328297 α) (w109546 α)⟩)
    (fun α => ⟨w248707 _ w150670 α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w743012 (w220048 θ)) α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w743012 (w736820 θ)) α (w553413 α) (w328297 α) (w109546 α)⟩)
    w090999 hQ₂ (fun α => (w941211 α).trans w015004)
    (fun α => w248707 _ (w220048 θ) α (w090999 α) (w900818 α) (w941211 α))
  refine ⟨⟨ζ', hζ', w792382 θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := w623087.w792382 θ q' s.w305471 X hX; have a2 := hn2 X hX
      have a3 := s.w305471 X hX
      have hpi : (w889322.v361912 fun α => (cast (congrArg (w551197 w sc (q α)) (w337014 α)) (ζ' α)).tow889322) =
          w889322.v361912 fun α => (s.ζ α).tow889322 := congrArg w889322.v361912 (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (w792382 θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((w792382 θ q' s.y).Y X)
          ((w792382 θ q' (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) ((w889322.v361912 fun α => (s.ζ α).tow889322).Y X)
        have t2 := dist_triangle ((w792382 θ q' s.y).Y X) ((w889322.v361912 fun α => (s.ζ α).tow889322).Y X) (s.y.Y X)
        rw [dist_comm ((w889322.v361912 fun α => (s.ζ α).tow889322).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.w890057])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
      have w522544 : 0 ≤ w480636 := le_trans (div_nonneg zero_le_one (by linarith [hr.w890057])) hr.w458423
      exact v477383.w975957 s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) w522544)) X hX
    have w568529 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have w752668 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := w801520 w752668 w569872 hr.w890057 hr.w458423 θ.coe_nonneg w345045
    have w807230 : 0 < S₁ := by linarith [hr.w890057]
    have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hr.w458423
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have w411156 : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have w017561 : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.w890057])
        _ = S₁ := Real.sqrt_sq w807230.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have w190203 : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [w094685 α] : (0 : ℝ) < q α).ne'
      have w944487 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [w693152 α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => w190203 α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => w944487 α),
        Real.log_prod (fun α _ => w190203 α), Real.log_prod (fun α _ => w944487 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [w693152 α]) (w402867 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have w044508 : D ≤ S / 10 ^ 9 := by have := hr.w414919; linarith
    have w775088 := v477383.w888137 hr θ (by linarith [hr.w890057] : (θ : ℝ) ≤ S₁) q' w411156 w017561 hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / w480636)) + 10 ≤ S₁) w044508 s.rat
    exact v477383.w975957 w775088 (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right w345045 w522544.le])
  · intro X hX
    have a1 := w623087.w792382 θ q' s.w305471 X hX; have a2 := hn2 X hX
    rw [show (w889322.v361912 fun α => (cast (congrArg (w551197 w sc (q α)) (w337014 α)) (ζ' α)).tow889322) =
      w889322.v361912 fun α => (ζ' α).tow889322 from congrArg w889322.v361912 (funext fun α => w955419 (w337014 α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((w792382 θ q' s.y).Y X)
      ((w792382 θ q' (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) ((w889322.v361912 fun α => (ζ' α).tow889322).Y X)
    nlinarith [mul_le_mul_of_nonneg_right w244091 hsq]
  · intro δ hA
    have hp : ∀ α m μ, w858600 h η P α m μ ≤ 1 := by
      intro α j μ; simp only [w858600, w189047.w321324]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := w648824.w987399 hT hcard w015004 w663229 w456335 hp (fun α => (w985840 α).1) w908310 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        w248707 _ (w220048 θ) α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w736820 θ) α (Q α) (hl α).1 (hl α).2,
        w248707 _ w150670 α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w743012 (w220048 θ)) α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w743012 (w736820 θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => w049990 _ (w736820 θ) α (q' α) (w379563 α) (w539763 α)) hA
    have heq : w858600 h η (w391350 θ P) = fun α m μ => min (w858600 h η P α m μ) θ := funext w337014
    have w032394 : w648824.v670591 sc 4 ≤ o₁ sc := by
      unfold o₁ w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact v477383.w879698 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end w920300.w502244
