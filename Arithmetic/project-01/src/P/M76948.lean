import P.M11620
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w456837
open Matrix Complex NumberField
open w810138.w645496 (w870640 w231743 v489348)
variable {g M : ℕ}

def w355143 (k : w870640) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem v377789 (M0 : 0 < M) (k : w870640) [NumberField k] (c₀ : w529675 g M) (y : w529675 g M → k) (w223984 : y c₀ = 1)
    (T₀ : Finset (w529675 g M)) (hT₀ : w590911 T₀) (w744651 : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (w160042 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (w711549 : w521768 O σ)
    (c₂ : w529675 g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, w588463 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : w529675 g M → Fin A) (c₁ : w529675 g M), w678882 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, w355143 k (y c / y c') A p) := by
  classical
  have : Nonempty (w529675 g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have w253539 : y c' ≠ 0 := fun e => by simpa [e, w223984] using hc' c₀
  refine ⟨c', w253539, ?_⟩
  have w619415 : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [w223984]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (w744651 c hc) w253539
  obtain ⟨u, hu⟩ : ∃ u : w529675 g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at w619415 mem u0 ⊢
  by_cases good : ∀ b : v574918 g, ∃ c, w263970 b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := w658317 M0 _ good
    obtain ⟨c₁, w382937⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, w711549, fun _ => rfl, un,
      mem, w382937⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := w382937 c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [w619415]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (w559312 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, w837908, w553975, w382937, ord⟩ := w405995 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases w641148 : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := w641148
    exact .inr ⟨c, c0, pp, _, π, wp, w553975, (ha c c0).le.trans (pow_le_pow_right_of_le_one' w553975.le hc)⟩
  left
  push Not at w641148
  have pos : ∀ c, w263970 b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (w559312 (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have w986238 : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, w160042⟩ else ⟨a c, w641148 c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, w160042⟩ else ⟨a c, w641148 c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, w837908, w553975, w382937, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (w986238 c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (w986238 c c0).symm
  · exact (ha c c0).trans (congrArg _ (w986238 c c0).symm)

def w129223 (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def w684781 (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (w129223 q P ^ q * q)
def w974970 (q P : ℕ) : ℕ := 3 * P * w684781 q P + w129223 q P + P

theorem w364845 {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (w828684 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ w828684 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem w853711 : w807701 := by
  intro hC h1 h2 w513829 hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, w633870⟩ := w633870 hC hH h1 w513829 hT lv
  obtain ⟨c2, w485342⟩ := w485342 hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w529675 g M) = q := ⟨_, rfl⟩
  have w191004 : w497977 (w129223 q) := (((w497977.const 3).mul w497977.v011996).mul (w497977.const _)).add (w497977.const 1)
  have w069785 : w497977 (w684781 q) := ((w497977.const q).mul ((w497977.const _).mul (w497977.v011996.mul (w497977.const q)))).add
    ((w497977.const q).mul ((w191004.pow q).mul (w497977.const q)))
  have w462872 : w497977 (w974970 q) := ((((w497977.const 3).mul w497977.v011996).mul w069785).add w191004).add w497977.v011996
  obtain ⟨c, hc⟩ := (w069785.add (w497977.const 1)).mul (w462872.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 w660186 n0 hy w437290 hden w260135 w160042 AP hk hN hQ => or_iff_not_imp_left.2 fun w131407 => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (w115923 w437290.1)).2.2.2.1 N).1 hden
  have hc' : ((w684781 q P : ℝ) + 1) * (w974970 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P w260135
  have PQ : P ≤ w974970 q P := Nat.le_add_left _ _
  have w377109 : w129223 q P ≤ w974970 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have w413276 : (1 : ℝ) ≤ w974970 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < w129223 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have w492572 : (0 : ℝ) ≤ (w974970 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (w974970 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ w684781 q P * (w974970 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (w974970 q P : ℝ) ^ c1 ≤ (w974970 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ w413276 (Nat.le_add_right _ _)
  have t2 : (w974970 q P : ℝ) ^ c2 ≤ (w974970 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ w413276 (Nat.le_add_left _ _)
  have w040275 : ∀ c, y c ≠ 0 ↔ w814753 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, v455516, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = v455516 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, v455516, v455516, v455516, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, w744651⟩ : ∃ T₀, w590911 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, w228200⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.w344779 τ w660186.1
    exact ⟨T, (w228200 T).1 hT, fun c hc => (w040275 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := v738330 (ι := (w529675 g M × Finset (w529675 g M) × (k →+* ℂ) × w529675 g M) ⊕
      (w529675 g M × (w529675 g M → Fin (w129223 q P)) × w529675 g M) ⊕ w529675 g M × w529675 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ w588463 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ w678882 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => w355143 k (y i.2 / y i.1) (w129223 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / w974970 q P + (w974970 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / w974970 q P + (w974970 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / w129223 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, w711549, c₂, mv⟩ := hQ p hp
      obtain ⟨c', w253539, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := v377789 (w833992 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ w744651 _ p A1 pp pM O σ vp w711549 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), w253539, h⟩, ⟨.inr (.inl (c', a, c₁)), w253539, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((w633870 τ k c' _ 𝔥 N (w974970 q P) v T φ c₁ s _ w660186 ((w040275 c').1 (hs p hp).1) (yr c') w437290 hpr (w260135.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => w131407 (w920146 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((w485342 τ k c' _ 𝔥 N (w974970 q P) v (fun c => a c) c₁ s _ w660186 ((w040275 c').1 (hs p hp).1) (yr c') w437290 hpr
          (w260135.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (w744651 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans w377109) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => w131407 (w920146 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (w129223 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have w747348 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (w129223 q P ^ q * q) : ℕ) : ℝ) ≤ w684781 q P :=
    Nat.cast_le.2 (by unfold w684781; gcongr)
  have w583709 := mul_le_mul_of_nonneg_right w747348 (add_nonneg (div_nonneg h0 (zero_le_one.trans w413276)) w492572)
  have w462446 := w364845 (n := w684781 q P) h0 P0 (zero_lt_one.trans_le w413276)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have w810668 := w364845 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have w623347 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 w160042) (Nat.cast_le.2 AP)
  have w355749 := div_nonneg h0 P0.le
  linarith
end w810138.w527224.w456837
