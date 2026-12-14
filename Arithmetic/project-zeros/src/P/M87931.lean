module

public import P.M65327
public import P.M23067
public import P.M00916
public import P.M63204
public import P.M16091
public import P.M05341
public import P.M60352
public import P.M03469
public import P.M58647
public import P.M67785
public import P.M27969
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

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem w469257 (K : σ → w189047) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (w391350 θ K α).w321324 h η = fun m μ => min (w858600 h η K α m μ) θ := by
  funext j μ
  simp only [w189047.w321324, w391350, w858600]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem w959974 {K P : σ → w189047} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).w321324 h η = fun m μ => w858600 h η K α m μ - θ := by
  funext j μ
  simp only [w189047.w321324, w858600]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem w999205 {K : σ → w189047} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).v364617 m k₀ k₁) (α : σ) :
    (w391350 θ K α).v364617 m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w391350]
    exact min_le_min_right θ (ha k hij)
  · simp only [w391350]
    exact (min_le_left _ _).trans (hle j k)
  · simp [w391350, hz j k hj]
  · refine hs j k fun h0 => w713276 ?_
    simp [w391350, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem w188763 {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have w404670 : 0 < T := by linarith
  have w180663 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w957931 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log w404670]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have w400209 : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have w238992 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have w255637 : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have w876273 : lo ≤ L := le_max_left _ _
  have w262360 : 0 ≤ L := le_trans (by linarith) w255637
  have w603626 : 1 ≤ Real.exp L := Real.one_le_exp w262360
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [w908310 α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log w190203, w957931]
      _ ≤ Real.exp L := Real.exp_le_exp.2 w255637
      _ ≤ _ := w400209
  · calc lo ≤ L := w876273
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) w400209
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) w400209) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem w955419 {w : w883580.w178017} {sc : w816080} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.w514595 sc Q a) : (hab ▸ J : w.w514595 sc Q b).tow223076.tow889322 = J.tow223076.tow889322 := by
  subst hab
  rfl

private def w253430 (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem w118975 {w : w883580.w178017} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, w889322 w (ZMod (Q s))) (hN : ∀ s (X : w131897 → ZMod (Q s)), w369767 X → w521195 ((F s).Y X))
    {y : w889322 w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le w961946 (w889322.v361912 F) y δ) :
    Le (w936019 (Q := fun i => Q (Sum.inr i)) (P := P)) (w889322.v361912 fun i => F (Sum.inr i)) y δ := by
  classical
  have w144428 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => w936019 (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [w936019] at this
      exact add_right_cancel this
    · funext i
      simp [w936019]
  have w435953 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (w936019 (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have w357742 : ∀ d, Function.Bijective fun a => act' a d := fun d => (w144428 d).prodMap (w435953 d)
  have hcomm : ∀ a d, w253430 Q (act' a d) = w961946 (w253430 Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := w051597.w396166 h (w080701.w546029 (w253430 Q)) w357742 hcomm
  have h3 := w432844 (w643525 := w936019 (Q := fun i => Q (Sum.inr i)) (P := P)) w144428 (fun _ _ => rfl) h2
  have h4 : w623087 (push (v663963 (w253430 Q) (w080701.w546029 (w253430 Q)) (w889322.v361912 F)))
      (w889322.v361912 fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, w767853⟩ := w264918 (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : w369767 (v908891 A U) := w250976.2 ⟨hA, hU, w767853.symm⟩
    rw [w870069 _ A U hAU]
    have w512847 : w369767 fun o => w253430 Q (v908891 A U o) :=
      w063112.w523873 hAU (w253430 Q)
    have hZ' := (w834876 (E := fun s o => w253430 Q (v908891 A U o) s)).1 w512847
    obtain ⟨K, hK, hmem, hKN⟩ := w525773 (W := w.A.tow058570) hZ'.2
      (x := fun s => (F s).Y fun o => w253430 Q (v908891 A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := w534608 hK hmem
    have hL : (w889322.v361912 fun i => F (Sum.inl i)).Y U ∈ K := w208950 hK _ fun i => hmem (Sum.inl i)
    have w182589 := (w889322.v361912 fun i => F (Sum.inl i)).fix U hU
    have w276029 := (w889322.v361912 fun i => F (Sum.inr i)).fix A hA
    have hY : (v663963 (w253430 Q) (w080701.w546029 (w253430 Q)) (w889322.v361912 F)).Y (v908891 A U) =
        (w889322.v361912 fun i => F (Sum.inl i)).Y U ⊞₂ (w889322.v361912 fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, w106827 w767853 (w063112.w656511 A) (hKN _ hL) w182589 w276029, w565168.w606451 w276029,
      dist_self]
  simpa using w257263 h3 h4

end Helpers

theorem w252399 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u lo U δ →
    (∀ ζ : ∀ α, w551197 w sc (q₁ α) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    v974137 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ w413510 / 10 ^ 9 →
    (∀ (w935852 : σ → ℕ) [∀ i, NeZero (w935852 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ w935852 i) →
        (∀ i, lo ≤ Real.log (w935852 i) ∧ Real.log (w935852 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.w514595 sc (w935852 i) (w858600 h η P i),
          Le w936019 (w889322.v361912 fun i => (J i).tow223076.tow889322) (w648824.w406929 θ qx u)
            ((δ + w648824.v670591 sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ w413510 S₁ w480636 s θ u
    hT _ hSup hK _ hP w437934 w663229 hKP _ hcard hUT hlo _ w922698 w908310 w100591 w255491 _ w396377 _ w339513 _ _ _ _ w726839 _ _ _ _ _ _ _ _ _ _ w935852 _ w305288
    w328514 J
  have w957931 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have w462571 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ w857782
  have w766777 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [w255491 α]
  have hp : ∀ α m μ, w858600 h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [w858600, w189047.w321324]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q' α) (w858600 h η K α)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => min (w858600 h η K α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => w858600 h η K α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q' α) ((1 / 2 : ℝ≥0) • w858600 h η K α)) ∧
        Nonempty (w.w514595 sc (Q' α) ((1 / 2 : ℝ≥0) • (w858600 h η K α + fun m μ => min (w858600 h η K α m μ) θ))) ∧
        Nonempty (w.w514595 sc (Q' α) ((1 / 2 : ℝ≥0) • (w858600 h η K α + fun m μ => w858600 h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← w469257 K θ h η α]
      exact (hSup _ (w999205 hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← w959974 hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [w858600]
      rw [← v599355.w594127.w255512.w906014]
      exact (hSup _ (v599355.w594127.w255512.w820370 (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [w858600]
      rw [← v599355.w594127.w255512.w735198]
      exact (hSup _ (v599355.w594127.w255512.w477993 (hK α) (v599355.w594127.w255512.w189786 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [w858600]
      rw [← v599355.w594127.w255512.w395411]
      exact (hSup _ (v599355.w594127.w255512.w477993 (hK α) (v599355.w594127.w255512.w791517 (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : w551197 w sc (qx α) (fun m μ => w858600 h η K α m μ - θ), w648824.w464626 ζ := by
    intro α
    rw [← w959974 hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have w480935 : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (w462571 c)
        _ ≤ q₁' α := w339513 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (w462571 10)
        _ ≤ qx α := w396377 α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (w462571 10)
        _ ≤ q α := w255491 α
    have l1 := Real.log_le_log hq3 w480935
    have w079641 := Real.log_le_log (hq3.trans_le w480935) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((w100591 α).trans l1) (by linarith [w908310 α])
  have hA := w648824.w175054 hT hσ hUT w663229 w437934 hp w766777 w908310 u hex hcell w726839
  obtain ⟨QL, w946514, w928854⟩ := w188763 w957931 hlo w908310
  have w667840 := hex QL (fun i => (w928854 i).1) (fun i => ⟨(w928854 i).2.1, by linarith [(w928854 i).2.2]⟩)
  have hPe : ∀ i, w858600 h η P i = fun m μ => w858600 h η K i m μ - θ := fun i => w959974 hKP h η i
  let w254456 : ∀ i, w.w514595 sc (w935852 i) (fun m μ => w858600 h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.w514595 sc (Sum.elim QL w935852 s) (Sum.elim (fun α m μ => min (w858600 h η K α m μ) θ)
      (fun α m μ => w858600 h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (w667840 i).2.1.some
    | Sum.inr i => w254456 i
  have h1 := hA (Sum.elim QL w935852)
    (fun s => match s with
      | Sum.inl i => (w928854 i).1
      | Sum.inr i => w305288 i)
    (fun s => match s with
      | Sum.inl i => (w928854 i).2
      | Sum.inr i => w328514 i) J'
  have hN : ∀ s (X : w131897 → ZMod (Sum.elim QL w935852 s)), w369767 X → w521195 ((J' s).tow223076.tow889322.Y X) := by
    intro s X hX
    exact w518011 ((J' s).tow223076.tow889322.mean X hX)
  have h2 := w118975 (fun s => (J' s).tow223076.tow889322) hN h1
  have w887369 : (fun i => (J' (Sum.inr i)).tow223076.tow889322) = fun i => (J i).tow223076.tow889322 :=
    funext fun i => w955419 (hPe i) (J i)
  rw [w887369] at h2
  refine w879698 h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have w341115 : w648824.w729643 sc ≤ w648824.v670591 sc 4 := by
    unfold w648824.w729643 w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  linarith

end w920300.v468098.w418820
