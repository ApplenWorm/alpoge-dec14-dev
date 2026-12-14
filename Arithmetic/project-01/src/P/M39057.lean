module
public import P.M36938
public import P.M63948
public import P.M35996

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module w808686

namespace w082774

private theorem w586498 {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 s P) (hs : s ≤ s') :
    v992012 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem w359038 {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : w364882.w730643 s I)
    (hs : s ≤ s') : w364882.w730643 s' I := by
  obtain ⟨f, hf, w477261⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, w586498 (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [v992012]⟩
  · obtain ⟨a, ha⟩ := w477261 F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem w587752 {𝒞 : Cone} {g : ℕ} {𝓗 : w303889 𝒞 g} {s s' : ℕ} (h : 𝓗.v686540 s) (hs : s ≤ s') :
    𝓗.v686540 s' where
  w849280 := h.w849280.trans hs
  w382262 := ⟨fun f => w586498 (h.w382262.1 f) hs, fun E => w586498 (h.w382262.2.1 E) hs,
    fun a e e' c => w586498 (h.w382262.2.2.1 a e e' c) hs, fun α => w586498 (h.w382262.2.2.2 α) hs⟩
  generated := w359038 h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => w586498 (hb.2 k) hs⟩, hI⟩

private theorem w645025 {𝒞 : Cone} {g : ℕ} {𝓗 : w303889 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.w767388 N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.w767388 N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := w441119 L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.w643439.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.w686491.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem v159485 {G : ℕ → ℕ} (hG : V.w618655.w767388 G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + w194281 g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.w188650 _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.v073861 h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.v707039 (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.v073861 h2)
  have w715732 : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.w397981 _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.v904578 (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.v904578 (i := 3) w715732 hsq
  have hN : w194281 g n ≤ G^[5] (g + n + M + d) := hG.v904578 (i := 4) h4 (hG.up hn1 (by norm_num))
  have w911673 : s + w194281 g n ≤ G^[6] (g + n + M + d) := hG.v707039 (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + w194281 g n + d ≤ G^[7] (g + n + M + d) := hG.v707039 (i := 6) w911673 (hG.up hd (by norm_num))
  have w376869 : G (s + w194281 g n + d) ≤ G^[8] (g + n + M + d) := hG.v073861 h7
  have w110434 : G s ≤ G^[4] (g + n + M + d) := hG.v073861 h3
  have w004267 : G (s + w194281 g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.v707039 (i := 8) w376869 (hG.up w110434 (by norm_num))
  have w754179 : G (s + w194281 g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.v707039 (i := 9) w004267 (hG.up hn (by norm_num))
  exact hG.v073861 w754179

private theorem v847862 (hL : w273462) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.w618655.w767388 G)
    (hC : w267325 G M₁) (hR : w535545 G) (hS : w033111 G) (w097116 : w856274 G)
    (hP : w798252 M₂ G) (hA : w945044 G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (w194281 g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : w935068 g M → L}
    (hy : w046480 i (w667951 M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := w441119 L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : w935068 g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : w046480 i (w667951 M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have w313712 : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (w194281 g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨w378092, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, w253493⟩ := hR g M hM (dvd_trans (by norm_num) w378092.2.2.1)
  have hRs : w631448 s R := fun a e e' =>
    ⟨fun c => ⟨w586498 ((w253493 a e e').1 c).1 hs₀, ((w253493 a e e').1 c).2⟩, (w253493 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.w961102
  choose w535036 U hU using fun α => (hα α).2
  have hUs : ∀ α, v992012 s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, w535036 α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have w712974 : (w209312 T R U).v686540 (G s) := hS g M s T R U w378092 hT hRs hUs
  have w635146 : (w209312 T R U).v602443 := hL g M s T R U w378092 hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := w097116 g M s T R U w378092 hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, w926297⟩ := hP g M s T R U w378092 hT hRs hUs (w194281 g n) hM₂ τ hτ L i y₁
    (T.w693887.symm c₀) hp₁ (by simpa using w313712)
  have w446455 : (w209312 T R U).w636955 b (G (s + w194281 g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (w209312 T R U) L L' (y₁ ∘ T.w693887) x (T.w693887.symm c₀) E₀
    (w587752 w712974 (by omega)) w635146 (by omega) w446455 (w645025 w926297 (by omega))
  beta_reduce at hbelow
  unfold w098372 at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + w194281 g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast v159485 hG hsle
  linarith

end w082774

open w082774 in
public theorem w664929 : w082774 := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS w097116 hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (w194281 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (w194281 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := w441119 L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (w194281 2 n) ∣ M at hdvd
      have hD := w441119 L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, w728137⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : w935068 2 M → L :=
        (fun q : w935068 1 M × w935068 1 M => y q.1 * y q.2) ∘ w773495 M with hY
      have hY' : w046480 i (w667951 M (w404292 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [w728137 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := v847862 hL hG hC hR hS w097116 hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.w188650 (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.w907279 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := v847862 hL hG hC hR hS w097116 hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end w439130.w611278.w960669
