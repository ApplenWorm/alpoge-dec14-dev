import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w266343 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ}
    (hB : U.w026923 B) (k : ℕ) : U.w026923 ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, w081924, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact w081924 _ _ ih hB

private lemma w549491 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ}
    (hφ : U.v414791 φ) (hψ : U.v414791 ψ) : U.v414791 (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', w081924 _ _ hB hC, w081924 _ _ hB' hC', by abel⟩

private lemma w213267 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.v414791 φ) (k : ℕ) : U.v414791 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', w266343 hM hU hB k, w266343 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma w654215 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.v414791 φ) (k : ℤ) : U.v414791 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', w266343 hM hU hB j, w266343 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, w266343 hM hU hB' j, w266343 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma w693908 {U : w166840 X n} {φ : X → ℝ} (hφ : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w599901 (hM : w110100) {d : ℕ} {U : w166840 X n} (hU : U.w169128) {y : X → v506607 d}
    {κ : X → ℝ} (hψ : U.w026923 (v034202 y)) (hκ : U.v414791 κ) (v : ℤ × ℤ × ℤ) : U.v414791 (U.v248192 y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.v414791 U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.v414791 (v034202 y) := ⟨v034202 y, 0, hψ, hz, (sub_zero _).symm⟩
  exact w549491 hM hU (w549491 hM hU (w654215 hM hU hα' _)
    (w654215 hM hU hψ' _)) (w654215 hM hU hκ _)

end Weights

private lemma w675962 {X : Type} {n d : ℕ} (U : w166840 X n) (y : X → v506607 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.v248192 y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.v248192 y κ v := by
  simp only [w166840.v248192, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma w923182 (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma w788215 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem w318231 : w228006 := by
  intro l w361913 common w421679 w118515 w562060 w966067 lowerBound w114024 deep w144795 n d M X _ U V y κ v
    hD w473158 η hη
  obtain ⟨w656426, hopen, w651147, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, w767044⟩ := w473158
  have hUs : U.w169128 := w656426.1
  obtain ⟨-, -, -, -, -, w510741, w072843, -, w868341⟩ := l.w998366 (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := w114024 (n + 1) d X U y hUs w651147
  have hκ : U.v414791 κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, w266343 l.w998366 hUs w072843 c,
      (add_sub_cancel_right _ _).symm⟩
  have w895817 : U.v414791 (U.v248192 y κ v) := w599901 l.w998366 hUs hψ hκ v
  obtain ⟨w569618, w762130, w121407, w557177⟩ := l.change (n + 1) X U V J w656426 hUV
  have hVs : V.w169128 := w569618.1
  obtain ⟨-, -, -, -, -, -, w841965, -, w737584⟩ := l.w998366 (n + 1) X V hVs
  obtain ⟨T, I, -, w337249, w778637, -⟩ := common (n + 1) X U V V J J w656426 hUV hUV
  obtain ⟨-, -, w405384, w008332⟩ := l.change (n + 1) X V T I w569618 w778637
  set g := V.w789529 (v384309 y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, w845670⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.v248192 y κ v) w656426 hopen w651147
      hind (fun i => w549491 l.w998366 hUs hκ (w213267 l.w998366 hUs w895817 i)) η hη
  obtain ⟨w820068, -, -, -, w833950⟩ := w557177 X' π e hcov
  obtain ⟨w614362, -, -, -, w249589⟩ := w008332 X' π e w820068
  obtain ⟨hWs, w000035, -⟩ := l.cover (n + 1) X X' V π e hVs w820068
  have w681963 : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).v179057 ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨w713276, -, -, -, -, w750111⟩ := l.line n
    obtain ⟨-, -, -, -, -, w937041, -, -, -⟩ := l.w998366 (n + 1) X' (V.pull π) hWs
    have w932139 := w361913.w474804 n X' (V.pull π) 0 hWs w937041
    have w297803 := w144795 n d m' e X X' U V J y κ π w656426 w651147 hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, w831488, hL2, w643367⟩ := (w932139.and ((w750111 X' (V.pull π) hWs).and w297803)).exists
    obtain ⟨hCs, w713593, -⟩ := hL2
    obtain ⟨-, -, -, -, -, w543904, -, -, -⟩ := l.w998366 1 X' ((V.pull π).v532100 L) hCs
    have w819175 : ((V.pull π).v532100 L).v838020 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have w720013 : 2 * g / m' ≤ η := by
      have w227465 : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ w227465]
      nlinarith [le_abs_self g]
    intro m hm
    have w681425 := w831488 m hm
    simp only [zero_add] at w681425
    have w181890 := w361913.w263489 X' ((V.pull π).v532100 L) 0 m hCs w543904 hm
    simp only [zero_add] at w181890
    rw [w923182 (fun k => (dim ((V.pull π).v179057 ((k : ℝ) • (V.pull π).α)) : ℤ)), w681425,
      Int.cast_natCast, w181890, w819175, w713593, w000035, le_div_iff₀ w681963]
    have w013463 := w643367
    push_cast at w013463 ⊢
    nlinarith [mul_le_mul_of_nonneg_left w720013 w681963.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have w998389 : V.w026923 U.α := w762130 _ w072843
    have hφ : V.w021741 (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span w841965) (Submodule.smul_mem _ t (Submodule.subset_span w998389))
    have w114966 := (w966067 n X V w569618).2.2 U.α w998389 t
    have hhom := (w118515 n X V _ w569618 hφ).2.1 m hm0
    have w879032 := (w562060 n X V T I _ w569618 w778637 (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have w369418 : T.α = U.α := by
      funext x
      simp only [w166840.α, w337249]
    have w152759 : V.w021741 ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span w841965)
    have w493937 := lowerBound n e X X' T π ((m : ℝ) • V.α) (w778637.1) w614362 (w405384 _ w152759)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((w737584 _ w152759).1.comp w820068.1.continuousOn fun _ hx => hx)
    rw [(w249589 _ hcont).2.2.1] at w493937
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [w369418, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, w879032, hhom] at w493937
    have key : (m : ℝ) ^ (n + 1) * (V.v957260 + t * ((n + 1) * V.w789529 U.α)) =
        (m : ℝ) ^ (n + 1) * V.v957260 - (2 * n + 4) * m ^ n * ((n + 1) * V.w789529 U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have w462571 : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ w681963, ← key]
    have := mul_le_mul_of_nonneg_left w114966 w462571
    have hdim : (((V.pull π).v179057 (((m : ℝ) • V.α) ∘ π))) = (V.pull π).v179057 ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at w493937
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := w845670 ⟨m, by omega⟩
    simp only at hb
    have w704958 : U.w021741 (U.v248192 y κ v) := w693908 w895817
    have w152759 : V.w021741 ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span w841965)
    have hβ : V.w021741 (U.v248192 y κ v - V.α) :=
      Submodule.sub_mem _ (w121407 _ w704958) (Submodule.subset_span w841965)
    have hmul := (w421679 (n + 1) X X' V π e ((m : ℝ) • V.α) (U.v248192 y κ v - V.α) h m w569618 w820068 w152759 hβ hh
      w767044).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.v248192 y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((w868341 _ (Submodule.smul_mem _ _ w704958)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(w833950 _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [w675962] at hsub
    obtain ⟨w916572, -, -, -, -, w525151, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have w564446 : U.w021741 (κ + (m : ℝ) • U.v248192 y κ v) :=
      Submodule.add_mem _ (w693908 hκ) (Submodule.smul_mem _ _ w704958)
    have := ((l.w329465 (n + 1) X' (U.pull π) w916572).2 _ (w525151 _ w564446)).2.1
    have hle : dim ((V.pull π).v179057 ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).v832321 ((κ + (m : ℝ) • U.v248192 y κ v) ∘ π)) :=
      hmul.trans (w788215 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).v179057 ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.w907786 (κ + (m : ℝ) • U.v248192 y κ v - (1 / 2 : ℝ) • v034202 y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ w681963]
    linarith

end w439130.w705092.v262492
