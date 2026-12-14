import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w367594 : w696078 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht w513829 h1 μ hμ
  have w875373 := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht w513829 h1
  have hC := T.w537204.w482450
  have hR := T.w537204.w246212.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.w537204.w899458 L Ω F b.1 S M.tow815563 (T.w537204.w974236 L Ω t₀ hB b) hM.tow398337
  have w779923 := T.w537204.form.w702814 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.w140320 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, w816711⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have w586492 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.w906912 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have w575353 : v951689 X M k (S.w278090 β) t ≠ 0 := fun h => by simp [h, w877358.v511322] at h1
  have v1 := (hM.w978195 (hO (S.w278090 β)).2.1).mpr w575353
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have w744651 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (w586492 γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.v259673, ∀ δ, M.v276258 Ω δ (t * M.gen X (S.w224517 γ) ^ k) = M.v276258 Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.w681958 _ _ _ ((map_ne_zero _).mpr c0) (w744651 γ), K.w461952 _ _ c0, zero_add]
  have w361913 : ∀ γ, (M.v276258 Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.v259673 then M.v276258 Ω (S.w224517 γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.v121985 (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.w858756 hC (w744651 γ) (hO γ).1).mp ((hM.w953710 hC hR hm.group γ (w744651 γ)).trans h)
  have w860464 : (S.w278090 β).2.v121985 (M.red (S.w278090 β).1 (t * M.gen X (S.w278090 β) ^ k)) = 1 := h1
  have ne : S.w224517 (S.w278090 β) ≠ S.w224517 β := fun h => f2 (S.w818513 h)
  have w617143 := w361913 (S.w278090 β) (by
    rw [if_pos f1, K.w697669 _ _ 1 (by rwa [one_smul]), one_smul, w860464, ← sg _ f1, w875373 _ tt, if_neg ne, if_pos rfl]
    rfl)
  have w702372 := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, w299637] at w702372
  have w310890 : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (w607921 μb).mp (hμ ▸ w702372)
  have w617146 : M.w393737 X k (S.w224517 β).1 t = b.1 μ := by
    have w321856 := T.loc.w034263 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (w321856 _ (hO _).1 v1).1
    have a2 := (w321856 _ (fun x hx => x.w981085 hC (w744651 _) (w617143 x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.w675989 v1, w877358.w926864 _ hC.w633397 ((hM.w978195 v1.le).mp v1), w860464, map_inv₀, w012748] at a2
    rw [w860464] at a1
    have w579066 : M.v (S.w224517 (S.w278090 β)).1 (t * M.gen X (S.w278090 β) ^ k) ≠ 0 := (map_ne_zero _).mpr (w744651 _)
    rw [← tt, ← (w779923 _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((w240364 μb w579066).mp (by linarith)) ((w240364 w579066 μb).mp (by linarith))
  have w269440 : ∀ γ, (∀ x, M.Over x γ → x.v121985 (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.w393737 X k γ.1 t →
      b.1 μ ≤ M.w393737 X k (S.w224517 γ).1 t → ∃ u ∈ M.v129527 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (w779923 γ k t).1, zpow_natCast] at a2
    rw [← (w779923 γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [w586492 γ]⟩
    · simpa only [add_zero] using x.w058150 hC.w633397 (x.w133803 hC.w041664 μ) (x.w981085 hC (w744651 γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ w713276 => ?_, ?_⟩
  · by_cases a2 : γ = S.w224517 (S.w278090 β)
    · refine w269440 γ (fun x hx => ?_) (by rw [hγ, w617146]) ?_
      · rw [a2] at hx ⊢
        rw [← w617143 x (M.w506214.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.v755959 hC.w633397]
      · rw [a2, S.w460929, ← (w779923 _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.v259673 := fun h => ((w816711 γ h).mp hγ).elim w713276 a2
      refine w269440 γ (w361913 γ ?_) (by rw [hγ, w617146]) (by rw [S.w104225.mp nn, hγ, w617146])
      rw [if_neg nn, w875373 γ hγ, if_neg w713276, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := w513829
    have w223984 := (co (S.w224517 β)).2.2.1
    rw [← (w779923 β k t).2.1, zpow_natCast] at w617146
    have w456816 : M.v (S.w224517 β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((w240364 ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have w942729 : ∀ a ∈ M.v129527 β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.w224517 β) * h →
        M.v (S.w224517 β).1 h = b.1 μ ∧ M.v276258 Ω (S.w224517 β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.w224517 β).1 (M.par (S.w224517 β) * h - t * M.gen X β ^ k) < M.v (S.w224517 β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.w224517 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, w617146]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt w456816
      have w624511 := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, w223984, one_mul, w617146] at w624511
      have w886459 : M.v276258 Ω (S.w224517 β) (M.par (S.w224517 β) * h) = M.v276258 Ω (S.w224517 β) (t * M.gen X β ^ k) :=
        hM.w597071 hC hR (hm.group _) _ s2
      rw [← sg β n1, w875373 _ rfl, if_pos rfl, K.w681958 _ _ _ (x0 _) fun h' => μb (by rw [← w624511, h', map_zero]),
        K.w697669 _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at w886459
      exact ⟨w624511, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (w942729 a ha h e).1.le
    have y2 : M.par (S.w224517 β) ∈ M.ring hC β := by
      have := (hM.par (S.w224517 β)).1
      rwa [M.w873980] at this
    have m1 : a + M.par (S.w224517 β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.w224517 β) * a') + M.par (S.w224517 β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := w942729 _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.w697669 _ _ μ⁻¹ (by rwa [inv_smul_smul₀ w310890]), inv_smul_smul₀ w310890] at s2
    rw [w815563.ev, hm.w901253 (fun c hc => b.v328374 hc) hg]
    exact (w877358.v385516 _ hC ((hM.w978195 s1.le).mp s1) (.inr s2.ge)).mpr s2

end w439130.w893729.Loc
