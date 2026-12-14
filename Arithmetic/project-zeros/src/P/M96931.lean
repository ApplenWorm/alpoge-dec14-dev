module

public import P.M65327
public import P.M23067
public import P.M00916
public import P.M63204
public import P.M16091
public import P.M05341
public import P.M60352
public import P.M18009
public import P.M59365
public import P.M03621
public import P.M80661
public import P.M70893
public import P.M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w418820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section w363008

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w018571 {w : w883580.w178017} {sc : w816080} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : w551197 w sc n a) (hζ : w648824.w464626 ζ) : ∃ ζ' : w551197 w sc n b, ζ'.tow889322 = ζ.tow889322 ∧ w648824.w464626 ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem w182359 {w : w883580.w178017} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, w889322 w (ZMod (Q s))) :
    w623087 (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (w080701.w546029 _)
        (w889322.box (w889322.v361912 fun i => F (Sum.inl i)) (w889322.v361912 fun i => F (Sum.inr i)))) (w889322.v361912 F) 0 := by
  intro X hX
  have hZ' := (w834876 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := w525773 (W := w.A.tow058570) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨w518011 ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := w534608 hK hmem
  have hL : (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (w080701.w546029 _)
        (w889322.box (w889322.v361912 fun i => F (Sum.inl i)) (w889322.v361912 fun i => F (Sum.inr i)))).Y X =
      w381257 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        w381257 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (w889322.v361912 F).Y X = w381257 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end w363008

section w148036

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem w344268 (K : σ → w189047) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (w391350 θ K α).w321324 h η = fun m μ => min (w858600 h η K α m μ) θ := by
  funext j μ
  simp only [w189047.w321324, w391350, w858600]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem w373857 {K P : σ → w189047} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).w321324 h η = fun m μ => w858600 h η K α m μ - θ := by
  funext j μ
  simp only [w189047.w321324, w858600]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma w039606 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (w029106 : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : w189047.v364617 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp [h3 j k hj, w029106]
  · exact h4 j k fun h => w713276 (by simp [h, w029106])

private lemma w103146 (P : w189047) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (w029106 : f 0 = 0) :
    w189047.w321324 (fun j k => f (P j k)) h η = fun j μ => f (w189047.w321324 P h η j μ) := by
  funext j μ
  unfold w189047.w321324
  split_ifs <;> simp [w029106]

private lemma w986233 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma w302963 {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have w143865 : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [w143865]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end w148036

theorem w842686 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → w189047} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s : ℝ} (θ : ℝ≥0) (u : w889322 w (∀ α, ZMod (q α))),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).v364617 m k₀ k₁) → (∀ α, (P' α).v364617 m k₀ k₁) → (∀ α, (P α).v364617 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.w514595 sc (q α) (w858600 h η K α),
      w623087 u (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u lo U δ →
    (∀ ζ : ∀ α, w551197 w sc (q₁ α) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    v974137 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / w480636)) + 20 ≤ S₁ → D ≤ w413510 / 10 ^ 9 →
    ∃ st : v568754 w sc h η (Sum.elim (w391350 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log w413510)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / w480636)) + 20) (o + (20 + 4 * θ) * w480636) (ε + w648824.w729643 sc),
      st.y = w648824.w406929 θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s θ u
    hT _ hSup hK _ hP w965683 w663229 hKP _ hcard hUT hlo _ w922698 w908310 w100591 w255491 _ w396377 _ w339513 _ _ w752278 w806686 w775088 _ _ _ _ _
    w080981 hs1 hsS w931515 hRS hR' w868476
  have w957931 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w203211 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have w462571 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ w857782
  have w766777 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [w255491 α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), w255491 α, w462571 10]
  have w480935 : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), w339513 α, w462571 c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), w396377 α, w462571 10]
    linarith
  have w140654 : ∀ α, zc ≤ Real.log (qx α) := fun α => (w100591 α).trans (Real.log_le_log (pos _) (w480935 α))
  have w833470 : ∀ α, zc ≤ Real.log (q α) := fun α => (w140654 α).trans (Real.log_le_log (pos _) (hxq α))
  have w062544 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (w062544 α)
  have w679150 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w908310 α]
  have w993098 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.w514595 sc n fun j μ => f (w858600 h η K α j μ)) := by
    intro f hf w029106 hf1 α n _ h1 h2
    have := (hSup _ (w039606 (hK α) f hf w029106 hf1)).1 n h1 h2
    rwa [w103146 _ _ _ f w029106] at this
  have w739320 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : w551197 w sc n (fun j μ => f (w858600 h η K α j μ)), w648824.w464626 ζ := by
    intro f hf w029106 hf1 α n _ h1 h2
    have := (hSup _ (w039606 (hK α) f hf w029106 hf1)).2 n h1 h2
    rwa [w103146 _ _ _ f w029106] at this
  have w493517 : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log w404670]
  choose Q₀ w359129 w257391 w299541 using fun α => w986233 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(w359129 α).ne'⟩
  have w669295 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← w493517 _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (w257391 α)
  have w771675 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (w257391 α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have w220155 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := w299541 α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [w908310 α])
    linarith
  choose Q₂ w173544 w701123 w800496 using fun α => w986233 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(w173544 α).ne'⟩
  have w853590 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← w493517 _ (pos _)]; exact w701123 α
  have w900818 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (w701123 α)
    rw [Real.log_exp] at this
    linarith [w771675 α]
  have w977650 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w220155 α]
  have w006631 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w800496 α, w220155 α]
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w977650 α).trans hUT
  have w435889 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w006631 α).trans hUT
  have w343355 : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have w247583 : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have w815849 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have w907265 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have w242798 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have w966133 : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have w605439 : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have w034077 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have w051587 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have w181418 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.w514595 sc (q α) (w858600 h η K α) := fun α =>
    (w993098 id monotone_id rfl (fun _ hx => hx) α (q α) (w806686 α) (w062544 α)).some
  choose w858500 w669699 w375782 using fun α => w648824.w985539 hT (w679150 α) (J α)
  choose w872185 w124710 using fun α => w739320 _ w343355 (by simp) w966133 α (q α) (w833470 α) (w062544 α)
  choose w791017 w446229 using fun α => w739320 _ w247583 (by simp) w605439 α (qx α) (w140654 α) (hUx α)
  choose w595952 w681382 using fun α => w739320 _ w247583 (by simp) w605439 α (q α) (w833470 α) (w062544 α)
  choose w704485 w400598 using fun α => w739320 _ w815849 (by simp) w034077 α (q α) (w833470 α) (w062544 α)
  choose w262807 w765011 using fun α => w739320 _ w907265 (by simp) w051587 α (q α) (w833470 α) (w062544 α)
  choose w772550 w809160 using fun α => w739320 _ w242798 (by simp) w181418 α (q α) (w833470 α) (w062544 α)
  have w469651 := w648824.w259314 (a := w858600 h η K) w965683 w663229 hT hσ w858500 w872185 w791017 w595952 w375782 w124710 w446229 w681382 w704485 w262807 w772550
    w400598 w765011 w809160 w766777 w669295 w002768
    (fun α => ⟨w993098 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (w771675 α) (w977650 α),
      w993098 _ w343355 (by simp) w966133 α (Q₀ α) (w771675 α) (w977650 α),
      w993098 _ w247583 (by simp) w605439 α (Q₀ α) (w771675 α) (w977650 α)⟩)
    (fun α => ⟨w993098 _ w815849 (by simp) w034077 α (Q₀ α) (w771675 α) (w977650 α),
      w993098 _ w907265 (by simp) w051587 α (Q₀ α) (w771675 α) (w977650 α),
      w993098 _ w242798 (by simp) w181418 α (Q₀ α) (w771675 α) (w977650 α)⟩)
    Q₂ w853590 w435889 (fun α => w993098 _ w343355 (by simp) w966133 α (Q₂ α) (w900818 α) (w006631 α))
  have w901573 : w623087 u (w889322.v361912 fun α => (w858500 α).tow889322) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).tow223076.tow889322) = fun α => (w858500 α).tow889322 := funext fun α => (w669699 α).symm
    have := w752278 J
    rwa [e] at this
  have h1 := w920300.w648824.w623087.w581646 (q' := qx) θ w901573
  have w862524 : ∀ i, ∃ ζ' : w551197 w sc (q i) ((w391350 θ K i).w321324 h η), ζ'.tow889322 = (w872185 i).tow889322 ∧ w648824.w464626 ζ' :=
    fun i => w018571 (w344268 K θ h η i).symm (w872185 i) (w124710 i)
  have hSR : ∀ i, ∃ ζ' : w551197 w sc (qx i) ((P i).w321324 h η), ζ'.tow889322 = (w791017 i).tow889322 ∧ w648824.w464626 ζ' :=
    fun i => w018571 (w373857 hKP h η i).symm (w791017 i) (w446229 i)
  choose w034203 w571932 w962686 using w862524
  choose w535416 w653856 w232073 using hSR
  let w464911 : ∀ s, w551197 w sc (Sum.elim q qx s) ((Sum.elim (w391350 θ K) P s).w321324 h η) := fun s =>
    match s with
    | Sum.inl i => w034203 i
    | Sum.inr i => w535416 i
  have w601357 : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
    linarith
  have w584661 := w648824.w966452 (q' := qx) w080981 θ w601357 hs1 hsS w931515 hRS hR' w868476 w775088
  have h3 := w182359 (Q := Sum.elim q qx) (fun s => (w464911 s).tow889322)
  have eL : (w889322.v361912 fun i => (w464911 (Sum.inl i)).tow889322 : w889322 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (w889322.v361912 fun i => (w872185 i).tow889322 : w889322 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg w889322.v361912 (funext fun i => w571932 i)
  have w316332 : (w889322.v361912 fun i => (w464911 (Sum.inr i)).tow889322 : w889322 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (w889322.v361912 fun i => (w791017 i).tow889322 : w889322 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg w889322.v361912 (funext fun i => w653856 i)
  refine ⟨⟨w464911, fun s => ?_, w648824.w406929 θ qx u, w272972 _ w584661, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact w962686 i
    | inr i => exact w232073 i
  · have a1 := w623087.v663963 (w080701.w546029 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := w623087.v663963 (w080701.w546029 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) w469651 X hX
    have a3 := h3 X hX
    rw [eL, w316332] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact w302963 (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end w920300.v468098.w418820
