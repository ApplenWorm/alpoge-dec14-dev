module
public import P.M11679
public import P.M54912
import P.M31468
import P.M50559

@[expose] public section

namespace w000636

open w351061 w387988 Polynomial
open NumberField IsDedekindDomain Module

def w323390 (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def w941957 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma w321413 (c : ℕ → ℕ) (d : ℕ) :
    w323390 c d = 37 * w941957 (w941957 (w941957 c)) d + 1 := rfl

private lemma w733933 {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    w941957 b n ≤ w941957 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem w563083 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    w323390 c d ≤ w323390 c' d := by
  rw [w321413, w321413]
  have h3 := w733933 (w733933 (w733933 h)) d
  omega

private lemma w831525 {b : ℕ → ℕ} (hb : Computable b) :
    Computable (w941957 b) := by
  have w081924 : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (w081924.comp hb (hb.comp h2))
    (w081924.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (w081924.comp Computable.id (Computable.const 1))))

theorem w271983 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (w323390 c) := by
  have h := w831525 (w831525 (w831525 hc))
  have e : w323390 c = fun d => 37 * w941957 (w941957 (w941957 c)) d + 1 :=
    funext (w321413 c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma w398225 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma w338635 {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : w894528 S x) (he : IsIntegral ℤ e) : w894528 S (x - e) := fun v w573381 =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v w573381) (w398225 v he))

private lemma w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma w074143 {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma w844349 {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    w898727 T 2 z₁ := by
  intro v w573381
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v w573381
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', w977972⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 w977972]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def w046026 (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → w894528 T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + w698540 T + ∑ i, ht (k i))

private lemma w966015 {c : ℕ → ℕ} (hS : w503791 c) (n : ℕ) :
    w046026 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have w578897 : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, w578897 i, one_mul]
  have w813904 : ∀ i, w894528 T (β i) := fun i =>
    w894528.v587328 two_pos (by rw [hβ i]; exact w338635 hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (w813904 0) (w813904 1) (w813904 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := w441119 K
  have hT := w875128 T
  have w681963 : ∀ i, 0 ≤ ht (e i) := fun i => w552000 _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => w552000 _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        w698540 T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma w605581 {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, w046026 j n (b n)) (n : ℕ) :
    w046026 (j + 1) n (w941957 b n) := by
  have hD := w887091
  have hcast : (w941957 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [w941957]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have w730030 := w441119 K
  have hT := w875128 T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => w552000 _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => w552000 _
  by_cases w264725 : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (w264725 i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + w698540 T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at w264725
  obtain ⟨i₀, hi₀⟩ := w264725
  obtain ⟨L, _, _, _, ρ, hρ, hadj, w795580⟩ :=
    w722197 (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at w795580
  have w337119 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have w607361 : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, w337119]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have w439582 : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have w376249 : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : w894528 (w222682 L T) (algebraMap K L x) := hx.v790204
  have w762939 := w875128 (w222682 L T)
  have hDL := w441119 L
  have w745764 : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [w428660]
  have w426004 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, w658758]
      exact w552000 _
    · simp only [k', Function.update_of_ne hi, w428660, le_refl]
  have w447877 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => w552000 _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + w698540 (w222682 L T) + ∑ i, ht (k' i)) := by
    have w482950 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        w698540 (w222682 L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [w607361, hm, mul_one]) (w222682 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe w376249 hx' hk' w439582).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) w482950
    · refine (h₂ L (by rw [w607361, hm, mul_comm]) (w222682 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe w376249 hx' hk' w439582).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) w482950
  have w178376 : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := w773028 ρ 2
    rw [w337119, w428660] at h2
    have := w552000 ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => w552000 _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have w401770 := w552000 ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg w143865 w401770, mul_nonneg (mul_nonneg w143865 w143865) w401770]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [w428660, w745764] at hL
  have w500423 := w436699 (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + w698540 T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have w376869 : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have w820765 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have w482950 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + w698540 (w222682 L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left w482950 (by linarith)
    _ = _ := by ring


theorem w756796 {c : ℕ → ℕ} (hc : w503791 c) :
    w545453 (w323390 c) := by
  intro d
  have hR := w351903
  have w853793 : w046026 3 d (w941957 (w941957 (w941957 c)) d) :=
    w605581 (w605581 (w605581 (w966015 hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ w046026 3 d c' ∧
      ((w323390 c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, w853793, by rw [w321413]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ w567686 h12 h13 h23 hx hy heq
  have hD0 := w441119 F
  have hS0 := w875128 S
  have ha0 := w552000 a
  have w446405 := w552000 e₁
  have w370146 := w552000 e₂
  have w836816 := w552000 e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + w698540 S with hB
  have hB1 : 1 ≤ B := by linarith
  have w536415 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ w241348 a ∪ w241348 (e₁ - e₂) ∪ w241348 (e₁ - e₃) ∪
    w241348 (e₂ - e₃) with w954161
  have hy0 : y ≠ 0 := by
    have w713276 : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact w713276 (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v w573381
    simp only [w954161, Finset.mem_union, not_or] at w573381
    obtain ⟨⟨⟨⟨w651042, hva⟩, w538026⟩, w829577⟩, w377578⟩ := w573381
    exact ⟨not_not.mp ((w172054 ha).not.mp hva), w338635 hx he₁ v w651042,
      w338635 hx he₂ v w651042, w338635 hx w567686 v w651042,
      not_not.mp ((w172054 (sub_ne_zero.mpr h12)).not.mp w538026),
      not_not.mp ((w172054 (sub_ne_zero.mpr h13)).not.mp w829577),
      not_not.mp ((w172054 (sub_ne_zero.mpr h23)).not.mp w377578)⟩
  have w769165 : w898727 T 2 (x - e₁) := w844349 hy0 heq fun v w573381 => by
    obtain ⟨hva, h1, h2, h3, w714907, w098115, -⟩ := hloc v w573381
    exact ⟨hva, h1, h2, h3, fun hl => ⟨w074143 w714907 hl, w074143 w098115 hl⟩⟩
  have w744643 : w898727 T 2 (x - e₂) :=
    w844349 (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v w573381 => by
        obtain ⟨hva, h1, h2, h3, w714907, -, w431165⟩ := hloc v w573381
        rw [Valuation.map_sub_swap] at w714907
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨w074143 w714907 hl, w074143 w431165 hl⟩⟩
  have w164925 : w898727 T 2 (x - e₃) :=
    w844349 (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v w573381 => by
        obtain ⟨hva, h1, h2, h3, -, w098115, w431165⟩ := hloc v w573381
        rw [Valuation.map_sub_swap] at w098115 w431165
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨w074143 w098115 hl, w074143 w431165 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, w691590⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) w769165
  obtain ⟨k₂, β₂, -, hk₂, -, w530765⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) w744643
  obtain ⟨k₃, β₃, -, hk₃, -, w501186⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) w164925
  norm_num at w691590 w530765 w501186
  have w254762 : w894528 T x := fun v w573381 => hx v fun h => w573381 (by simp [w954161, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj w254762
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : w698540 T ≤ w698540 S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := w079263 (S ∪ w241348 a ∪ w241348 (e₁ - e₂) ∪
      w241348 (e₁ - e₃)) (w241348 (e₂ - e₃))
    have w780697 := w079263 (S ∪ w241348 a ∪ w241348 (e₁ - e₂))
      (w241348 (e₁ - e₃))
    have w991243 := w079263 (S ∪ w241348 a) (w241348 (e₁ - e₂))
    have u4 := w079263 S (w241348 a)
    have p1 := w790976 a
    have p2 := w790976 (e₁ - e₂)
    have w042049 := w790976 (e₁ - e₃)
    have w182631 := w790976 (e₂ - e₃)
    linarith
  have w391383 := w727055 e₁ e₂
  have w804893 := w727055 e₁ e₃
  have w751768 := w727055 e₂ e₃
  have w203211 := Real.log_two_lt_d9
  have w525283 : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have w404670 := w875128 T
  have w898619 : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + w698540 T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left w898619 hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end w000636
