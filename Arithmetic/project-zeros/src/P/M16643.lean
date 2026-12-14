module

public import P.M65327
public import P.M23067
public import P.M52460
public import P.M35778
public import P.M19419
public import P.M59365
public import P.M21759
public import P.M85882

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w732021

theorem w820161 {sc : w816080} (hT : w648824.w841544 sc) : 3 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    by_contra w262220
    have hlt : x < 3 := lt_of_not_ge w262220
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ w857782 (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have w574061 : w648824.v670591 sc 5 = x * w648824.v670591 sc 4 := by
    unfold w648824.v670591
    rw [hx, ← Real.rpow_add w404670]
    norm_num
  have h4 : 0 ≤ w648824.v670591 sc 4 := by unfold w648824.v670591; positivity
  rw [w574061]
  nlinarith

theorem w985793 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (w161837 θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * w480636) (ε + o₁ sc),
        s'.y = w145985 θ s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w161837 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := w648824.w976988
  obtain ⟨w032096, hca⟩ := w648824.w402890
  refine ⟨max cc w032096, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 θ q' _ hT _ hsup w348334 w100591 hqz w922698 w229801
    w080981 hRS w247499 w868476 w908310 w274091 w275866 hU hθ hq' hM1 w985160 s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w944431 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w616890 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
  have w313674 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ w857782
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have w216570 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have w691935 : ((cc : ℕ) : ℝ) ≤ ((max cc w032096 : ℕ) : ℝ) := by exact_mod_cast le_max_left cc w032096
  have w265813 : ((w032096 : ℕ) : ℝ) ≤ ((max cc w032096 : ℕ) : ℝ) := by exact_mod_cast le_max_right cc w032096
  have eL : (((max cc w032096 : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc w032096 : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have w874352 : 0 ≤ ((max cc w032096 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w154330
  have w826352 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have w100158 : lo + ((w032096 : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right w265813 30) w154330
    linarith
  have w843030 : ((w032096 : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have w246727 : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (le_max_left cc w032096)) (Nat.cast_nonneg _)) (hq' α).2.1
  have w940100 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) w922698) w229801
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (w313674 cc)) (w246727 α)
  have w226118 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (w402867 α)).trans (hlq α)
  have w824633 : ∀ α, (w161837 θ P α).v364617 m k₀ k₁ := w531379 θ w348334
  have w307267 : ∀ α, (w391350 θ P α).v364617 m k₀ k₁ := fun α => w772628 θ (w348334 α)
  have w415236 : ∀ α, w189047.v364617 (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => w394659 θ (w348334 α)
  have w602928 : ∀ α, (w161837 θ P α).w321324 h η = fun j μ => (P α).w321324 h η j μ - θ := fun α =>
    w959974 (P α) h η θ
  have w340073 : ∀ α, (w391350 θ P α).w321324 h η = fun j μ => min ((P α).w321324 h η j μ) θ := fun α =>
    w661207 (P α) h η θ
  have w072016 := fun α => w819292 (P α) h η θ
  have w597937 : ∀ α, ∃ ζ : w551197 w sc (q α) ((w161837 θ P α).w321324 h η), w648824.w464626 ζ := fun α =>
    (hsup _ (w824633 α)).2 (q α) (w100591 α) (hlq α)
  choose w668229 w489737 using w597937
  have w617717 : ∀ α, w623087 (w145985 θ (s.ζ α).tow889322) (w668229 α).tow889322 (w648824.v670591 sc 4) := by
    intro α
    have w094685 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le w094685 (w313674 10)
    obtain ⟨Q, w307765, hQx, w328297, w127002⟩ := w568162 (lo := lo) hx1
    have : NeZero Q := ⟨w307765.ne'⟩
    have w669174 : (0 : ℝ) < Q := by exact_mod_cast w307765
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast w307765) (w313674 10)
    obtain ⟨Q₂, w201064, w436210, w900818, w006631⟩ := w568162 (lo := lo) hx2
    have : NeZero Q₂ := ⟨w201064.ne'⟩
    have w619112 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos w404670 10).ne', Real.log_pow]; push_cast; ring
    have w163045 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul w669174.ne' (pow_pos w404670 10).ne', Real.log_pow]; push_cast; ring
    rw [w619112] at w127002
    rw [w163045] at w006631
    have w289131 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [w908310 α]) (by linarith)
      linarith
    have w931402 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have w745771 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w931402.trans hU
    have w797581 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := w745771.trans hU
    have fa : Nonempty (w.w514595 sc Q ((P α).w321324 h η)) := (hsup _ (w348334 α)).1 Q w328297 w931402
    have w357546 : Nonempty (w.w514595 sc Q fun j μ => min ((P α).w321324 h η j μ) θ) := by
      rw [← w340073 α]; exact (hsup _ (w307267 α)).1 Q w328297 w931402
    have fr : Nonempty (w.w514595 sc Q fun j μ => (P α).w321324 h η j μ - θ) := by
      rw [← w602928 α]; exact (hsup _ (w824633 α)).1 Q w328297 w931402
    have w245357 : Nonempty (w.w514595 sc Q₂ ((P α).w321324 h η)) := (hsup _ (w348334 α)).1 Q₂ w900818 w745771
    have w457382 : Nonempty (w.w514595 sc Q₂ fun j μ => min ((P α).w321324 h η j μ) θ) := by
      rw [← w340073 α]; exact (hsup _ (w307267 α)).1 Q₂ w900818 w745771
    have w941228 : Nonempty (w.w514595 sc Q
        ((1 / 2 : ℝ≥0) • ((P α).w321324 h η + fun j μ => min ((P α).w321324 h η j μ) θ))) := by
      rw [← w072016 α]; exact (hsup _ (w415236 α)).1 Q w328297 w931402
    have ch : ∃ w046715 : w551197 w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).w321324 h η + fun j μ => min ((P α).w321324 h η j μ) θ)), w648824.w464626 w046715 := by
      rw [← w072016 α]; exact (hsup _ (w415236 α)).2 (q α) (w100591 α) (hlq α)
    have w738687 : ∃ ζ' : w551197 w sc (q' α) (fun j μ => min ((P α).w321324 h η j μ) θ), w648824.w464626 ζ' := by
      rw [← w340073 α]; exact (hsup _ (w307267 α)).2 (q' α) (hq' α).2.2 (w226118 α)
    obtain ⟨w154145, w543378⟩ : ∃ w154145 : w551197 w sc (q α) (fun j μ => min ((P α).w321324 h η j μ) θ), w648824.w464626 w154145 := by
      rw [← w340073 α]; exact (hsup _ (w307267 α)).2 (q α) (w100591 α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).w321324 h η j μ - θ) = b →
        ∀ w791017 : w551197 w sc (q α) b, w648824.w464626 w791017 →
          w623087 (w145985 θ (s.ζ α).tow889322) w791017.tow889322 (w648824.v670591 sc 4) := by
      intro b hb w791017 w446229
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).w321324 h η) (θ := θ)
        hT hθ (hq' α).1 (w246727 α) hQx w119461 fa w357546 fr w738687 (Q₂ := Q₂) w436210 w797581 w245357 w457382 w941228 ch
        (s.good α) w543378 w446229
    exact key _ (w602928 α).symm (w668229 α) (w489737 α)
  have w278894 : 0 < w648824.v670591 sc 4 := by
    unfold w648824.v670591; exact Real.rpow_pos_of_pos w404670 _
  have w977415 : Real.sqrt (∑ _α : σ, w648824.v670591 sc 4 ^ 2) = w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq w278894.le, mul_comm]
  have w734129 : w648824.v670591 sc 4 ≤ o₁ sc := by
    show w648824.v670591 sc 4 ≤ w648824.v670591 sc 5
    exact w345579 w857782 (by norm_num)
  have w341115 : 3 * w648824.v670591 sc 4 ≤ o₁ sc := w820161 hT
  have w752278 : w623087 (w145985 θ s.y) (w889322.v361912 fun α => (w668229 α).tow889322)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := w623087.w145985 θ s.w305471 X hX
    have h2 : dist ((w145985 θ (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X) ((w889322.v361912 fun α => (w668229 α).tow889322).Y X) ≤
        w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [w438825 θ (fun α => (s.ζ α).tow889322) X hX, ← w977415]
      exact (w623087.v361912 (e := fun _ => w648824.v670591 sc 4) fun α => w617717 α) X hX
    have h3 := dist_triangle ((w145985 θ s.y).Y X) ((w145985 θ (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X)
      ((w889322.v361912 fun α => (w668229 α).tow889322).Y X)
    have h4 : w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right w734129 (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have w041318 : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le w216570 w922698
  have w662162 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr w041318
  have w042606 : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have w657359 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [w042606]; exact w388231 hqz
  have hS₁ := w080981.w890057
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) w080981.w458423
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have w526254 := w872002 hS₁ w080981.w458423 w080981.w922889 w662162 w657359 w663229
  have w715732 := w104171 hS₁ (by linarith) (le_of_eq_of_le w042606 w247499)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / w480636)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [w080981.w414919]
  have w775088 := w499848 w080981 θ (w663229.trans (by linarith)) w662162 w657359 hH hR hR' hD s.rat
  have w584661 : v542217 (w145985 θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * w480636) :=
    w975957 w775088 (by linarith) le_rfl (by nlinarith)
  have w914464 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q' α) (w858600 h η P α)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => min (w858600 h η P α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => w858600 h η P α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q' α) ((1 / 2 : ℝ≥0) • (w858600 h η P α + fun m μ => min (w858600 h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.w514595 sc (Q' α) ((P α).w321324 h η)) ∧
      Nonempty (w.w514595 sc (Q' α) (fun m μ => min ((P α).w321324 h η m μ) θ)) ∧
      Nonempty (w.w514595 sc (Q' α) (fun m μ => (P α).w321324 h η m μ - θ)) ∧
      Nonempty (w.w514595 sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).w321324 h η + fun m μ => min ((P α).w321324 h η m μ) θ)))
    refine ⟨(hsup _ (w348334 α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← w340073 α]; exact (hsup _ (w307267 α)).1 (Q' α) h1 h2
    · rw [← w602928 α]; exact (hsup _ (w824633 α)).1 (Q' α) h1 h2
    · rw [← w072016 α]; exact (hsup _ (w415236 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : w551197 w sc n (fun m μ => min (w858600 h η P α m μ) θ), w648824.w464626 ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : w551197 w sc n (fun m μ => min ((P α).w321324 h η m μ) θ), w648824.w464626 ζ
    rw [← w340073 α]
    exact (hsup _ (w307267 α)).2 n (w275866.trans h1) h2
  have w650064 : (fun α j μ => w858600 h η P α j μ - θ) = w858600 h η (w161837 θ P) := by
    funext α
    exact (w602928 α).symm
  have w726839 : ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
      w648824.w974681 sc (w858600 h η (w161837 θ P)) (w145985 θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := w858600 h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT w940100 hU hθ w100158 w843030 s.y w914464 hfc hδ
    rw [w650064] at h1
    exact w004620 le_rfl (by linarith) h1
  exact ⟨{ ζ := w668229, good := w489737, y := w145985 θ s.y, rat := w584661, w305471 := w752278 }, rfl, w726839⟩

end w920300.w502244
