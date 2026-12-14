module
public import P.M38405
public import P.M75680
public import P.M49041
public import P.M91086

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open NumberField IsDedekindDomain Module w681870
open scoped NNReal ENNReal

namespace w392253

theorem w406803 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem w516749 {s : w267866} {L : Type} [Field L] [NumberField L] {a : L →+* w687479}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.w652623 a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [w406803 _ ((map_ne_zero a).2 hc), w406803 _ hc, ← map_inv₀, hw]

theorem w319734 {s : w267866} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* w687479} {a' : L' →+* w687479} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.w652623 a w) (hw' : s.w652623 a' w') :
    w886516 w w' := fun c => by
  rw [← w516749 hw', ← w516749 hw, ← RingHom.comp_apply, hb]

theorem w216484 {F : Type} [Field F] [Algebra w687479 F] {g n : ℕ} {s : w267866} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * w922246 s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), w596148 s v (v489398 w687479 φ x) t ∧ 1 < r * t ^ n := by
  unfold w922246 at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem w514242 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : w449565 w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem w752993 (hB : w135282) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : w449565 w O T) (φ : K)
    (x : Fin g → K) : ∃ e, v489398 L φ x = v489398 L e T := by
  choose A hA using fun i => w514242 hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem w036645 (hB : w135282) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : v489398 L e T = v489398 L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • v489398 L 1 T = 0 := by
    unfold v489398 at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem w096168 (hM : w340221) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : v489398 L φ x = v489398 L e T) : v489398 L' (ψ φ) (ψ ∘ x) = v489398 L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold v489398
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold v489398 at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem w835024 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem w913398 (hB : w135282) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : w449565 w O T) {e : K}
    (h : w620455 L (O : Set K) (v489398 L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B w236528 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, v489398 L (a j) (f j) = v489398 L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : v489398 L e T = v489398 L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold v489398
    rw [Finset.sum_smul]
  rw [w036645 hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (w835024 O _ fun i k => by simpa using w236528 j i k)

end w392253

open w392253 w217716.w796349 in
public theorem w328047 : w684394 := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ w005232 g m s w n d w221939 hlt hn
  obtain ⟨v, t, hvt, h1⟩ := w216484 hn hlt
  obtain ⟨T, w658321, hch, w038046, w630952⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, w098677, hψ₂, w491690, w003287, hT, -, hO⟩ :=
    hD L K F a ψ w005232 g s v T w658321 hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : w886516 w w₂ := w319734 hab w221939 w491690
  obtain ⟨e, he⟩ := w752993 hB w003287 (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = w658321 := by
    have h := w096168 hM a' ψ₂ w098677.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, w038046] at h
    exact (w036645 hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap w687479 F (a' z) := fun z =>
    RingHom.congr_fun w098677.1 z
  have w437290 : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, w630952, w437290]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have w598112 : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := w402121 L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' w928376 j hj w'' c hc w448920
  have w246939 : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans w928376.1) z)
  subst w246939
  obtain ⟨β, hβ, w557776⟩ := hL₁ L'' b' w'' w448920
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, w827205⟩ := w654503.w134526 β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact w928376)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨w249121, w341341, w584280⟩ := w736774 L₂ K₂ g w₂ O T₂ w003287 L'' K'' w'' w827205 w557776
  have w197104 : m.w876779 L'' K'' = v489398 L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := w096168 hM β κ w827205.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : w620455 L'' (w249121 : Set K'')
      (v489398 L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc w249121 w341341.smooth fun r => (w341341.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [w197104] at h
    unfold v489398 at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ w249121 := w913398 hB w341341 hreg
  have w435866 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ w249121 := w584280 _ w598112
  have w533077 : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun w827205.1 (b d)
  have w145887 : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, w533077] at w145887
  have w579870 : (b'.comp a₁) d ≠ 0 := fun h0 => w145887 (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => w145887 (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ w249121 := by
    have h := w249121.mul_mem (w249121.pow_mem hce n) w435866
    rw [map_inv₀, map_mul, map_pow, w533077] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [w341341.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w579870))] at hmem
  exact hmem

end w439130.w611278.Dual
