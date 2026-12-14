module
public import P.M65327
public import P.M23067
public import P.M16091
public import P.M03621
public import P.M59365
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w796623 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem w008764 {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (w965683 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := w796623 hS₁
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w367731 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have w905690 : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have w463900 : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ w522544]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ w522544]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have w819175 : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem w793097 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ w480636 z R D o : ℝ} {θ : ℝ≥0}
    (hr : w142918 S S₁ w480636) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (w229801 : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : w889322 w (∀ α, ZMod (q α))} (h : v542217 y R D o) :
    v542217 (w648824.w406929 θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * w480636) := by
  have hS₁ := hr.w890057
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hr.w458423
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with w428303
  have w736648 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [w428303, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have w367731 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, w367731, hu2]; nlinarith
    nlinarith [h2]
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w492324 : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (w480655 α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (w492324 α).ne'),
      Real.log_prod (fun α _ => (w480655 α).ne'), Real.log_prod (fun α _ => (w492324 α).ne'),
      mul_pow, w367731, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (w492324 α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have w262054 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have w965683 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have w059894 := w008764 hS₁ hr.w458423 w965683 hr.w922889 w262054 hu1 hsS
  have hL := w796623 hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have w088852 := hr.w414919
  have h1 := w648824.w966452 (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold w648824.w406929
  refine w975957 (w272972 _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem w682412 {σ : Type} {P : σ → w189047} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).v364617 m k₀ k₁) (α : σ) : (w391350 θ P α).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k w713276 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => w713276 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem w469257 {σ : Type} (θ : ℝ≥0) (P : σ → w189047) (h η : ℝ) (α : σ) :
    (w391350 θ P α).w321324 h η = fun j μ => min ((P α).w321324 h η j μ) θ := by
  funext j μ
  simp only [w189047.w321324, w391350]
  split_ifs <;> simp

theorem w003760 {σ : Type} (θ : ℝ≥0) (P : σ → w189047) (h η : ℝ) (α : σ) :
    (w161837 θ P α).w321324 h η = fun j μ => (P α).w321324 h η j μ - θ := by
  funext j μ
  simp only [w189047.w321324, w161837]
  split_ifs <;> simp

theorem w327737 {sc : w816080} (hT : 1 ≤ sc.T) : w648824.w729643 sc ≤ o₁ sc := by
  unfold w648824.w729643 o₁ w648824.v670591
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem w423056 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, w889322 w (ZMod (Sum.elim q q' x))) :
    w623087 (v663963 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (w080701.w546029 _)
        (w889322.box (w889322.v361912 fun α => F (Sum.inl α)) (w889322.v361912 fun α => F (Sum.inr α)))) (w889322.v361912 F) 0 := by
  intro X hX
  obtain ⟨w815779, hI⟩ := (w834876 (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := w525773 (W := w.A.tow058570) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨w518011 ((F x).mean _ (w815779 x)), (F x).fix _ (w815779 x)⟩
  have heq : (v663963 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (w080701.w546029 _)
      (w889322.box (w889322.v361912 fun α => F (Sum.inl α)) (w889322.v361912 fun α => F (Sum.inr α)))).Y X = (w889322.v361912 F).Y X := by
    show _ = w381257 Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [w534608 hK hmem]
    rfl
  rw [heq, dist_self]

theorem w928880 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : w551197 w sc q a) (hζ : w648824.w464626 ζ) : w648824.w464626 (e ▸ ζ) ∧ (e ▸ ζ).tow889322 = ζ.tow889322 := by
  subst e; exact ⟨hζ, rfl⟩

theorem w303161 {w : w883580.w178017} {sc : w816080} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.w514595 sc Q a)) : Nonempty (w.w514595 sc Q b) := by
  subst e; exact h

theorem w394659 {P P' : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (hP' : P'.v364617 m k₀ k₁) :
    w189047.v364617 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨w860464, h2', w977972, w110434⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k w713276 => ?_⟩
  · have := add_le_add (h1 k hab) (w860464 k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, w977972 i k hi]
  · by_cases h0 : P i k = 0
    · refine w110434 i k fun w918091 => w713276 ?_
      simp [h0, w918091]
    · exact h4 i k h0

theorem w819292 (P P' : w189047) (h η : ℝ) :
    w189047.w321324 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.w321324 h η + P'.w321324 h η) := by
  funext j μ
  simp only [w189047.w321324, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w649958 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (he : e ≤ e') : w623087 y y' e' := fun X hX => (h X hX).trans he

theorem w503970 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ}
    (h : w623087 y y' e) (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem w533992 {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem w512422 {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le w404670]
    have := Real.exp_one_lt_d9
    have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans w754179 hT)
  have w957931 : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have w190203 : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [w190203 α])
  choose Q w146387 hQe hQl using fun α => w533992 (hx0 α)
  choose Q₂ w044630 w916961 w287537 using fun α => w533992 (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast w146387 α
  have w173544 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast w044630 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [w908310 α])
    linarith
  refine ⟨Q, Q₂, w146387, w044630, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (w480655 α), w957931]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (w332728 α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [w957931]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := w916961 α
  · rw [Real.le_log_iff_exp_le (w332728 α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (w173544 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (w916961 α)
  · linarith [w287537 α, hxu α]

end w920300.w450190
