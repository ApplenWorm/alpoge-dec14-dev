import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w806206 {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (w713276 : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => w713276 (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem w538245 : w649494 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht w513829 h1
  have hC := T.w537204.w482450
  have hR := T.w537204.w246212.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.w537204.w899458 L Ω F b.1 S M.tow815563 (T.w537204.w974236 L Ω t₀ hB b) hM.tow398337
  have w779923 := T.w537204.form.w702814 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have w321856 := T.loc.w034263 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, w816711⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.w224517 β).1 = 0 := (hS.2 _ (S.w093545.mpr n1)).mpr (by rwa [S.w460929])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨w979360, -, G2⟩, -⟩ := T.w906912 L Ω F t₀ hB X b S M hM
  have w586492 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => w979360.ne γ (by simp [h])
  have w575353 : v951689 X M k (S.w278090 β) t ≠ 0 := fun h => by simp [h, w877358.v511322] at h1
  have v1 := (hM.w978195 (hO (S.w278090 β)).2.1).mpr w575353
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have w744651 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (w586492 γ))
  have w361913 : ∀ γ, 0 ≤ M.v276258 Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.v259673 then M.v276258 Ω (S.w224517 γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.w943250 hC (w744651 γ) (hO γ).1).trans_eq (hM.w953710 hC hR hm.group γ (w744651 γ))
  have sg : ∀ γ ∈ S.v259673, ∀ δ, M.v276258 Ω δ (t * M.gen X (S.w224517 γ) ^ k) = M.v276258 Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.w140320 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.w681958 _ _ _ ((map_ne_zero _).mpr c0) (w744651 γ), K.w461952 _ _ c0, zero_add]
  obtain ⟨w792351, -, w172155⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ w979360).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ w792351).2.1 t t0 (S.w224517 β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine w806206 _ _ tt (fun h => f2 (S.w818513 h)) (fun γ : S.w931005 => M.v276258 Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (w172155 (S.w224517 β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := w513829
    have s1 := (w321856 _ f1 _ (hO _).1 v1).1
    rw [show (S.w278090 β).2.v121985 (M.red (S.w278090 β).1 (t * M.gen X (S.w278090 β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (w779923 _ k t).2.1, tt, ← (w779923 β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have w223984 := (co (S.w224517 β)).2.2.1
    have w118748 : M.v (S.w224517 β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (w744651 β)
    have s2 : M.v (S.w224517 β).1 (M.par (S.w224517 β) * h - t * M.gen X β ^ k) < M.v (S.w224517 β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.w224517 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((w240364 ((map_ne_zero _).mpr x0) w118748).mpr h')
    have w624511 := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, w223984, one_mul] at w624511
    have h0 : h ≠ 0 := fun h' => w118748 (by rw [← w624511, h', map_zero])
    have w886459 : M.v276258 Ω (S.w224517 β) (M.par (S.w224517 β) * h) = M.v276258 Ω (S.w224517 β) (t * M.gen X β ^ k) :=
      hM.w597071 hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.w224517 β).1 h h0
    rw [← w886459, K.w681958 _ _ _ (fun h' => by simp [h'] at w223984) h0, K.w697669 _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.w697669 _ _ c hc]
    have w407511 := (w321856 _ (S.w093545.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.w058150 hC.w633397 (x.w133803 hC.w041664 c) (hh.1 x (M.w506214.mp hx))) hc).1
    rw [K.smul, w624511] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have w215507 := congrArg w553964 hc
    have w579066 : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have w550863 := (w240364 one_ne_zero w579066).mpr hh.2.1
    rw [w309752 c0 w118748, w094607] at w215507
    rw [S.w460929, K.smul, w309752 c0 w579066, ((co β).2.2.2 n1).2] at w407511
    rw [w094607] at w550863
    have w702372 := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.w224517 β).2.v121985 (M.red (S.w224517 β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) w702372.le
    have := Int.cast_lt.mp this
    omega
  · have := w361913 (S.w278090 β)
    rw [if_pos f1, K.w697669 _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.w278090 β).2.v121985 (M.red (S.w278090 β).1 (t * M.gen X (S.w278090 β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := w361913 γ
    rwa [if_neg fun h => ((w816711 γ h).mp hγ).elim a1 a2, add_zero] at this

end w439130.w893729.Loc
