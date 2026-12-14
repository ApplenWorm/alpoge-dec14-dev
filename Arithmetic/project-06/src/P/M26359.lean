module

public import Mathlib

@[expose] public section

namespace w387988

open Matrix Module
open scoped MatrixGroups

variable {p : ℕ}

private def w031692 (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private def w252347 (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private lemma w947779 (t : ZMod p) :
    (w031692 t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, t; 0, 1] :=
  rfl

private lemma w146783 (t : ZMod p) :
    (w252347 t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; t, 1] :=
  rfl

private lemma w059144 : w031692 (0 : ZMod p) = 1 :=
  Units.ext <| by simp [w947779, one_fin_two]

private lemma w061453 (s t : ZMod p) :
    w031692 s * w031692 t = w031692 (s + t) :=
  Units.ext <| by simp [w947779, add_comm]

private lemma w955707 (t : ZMod p) (n : ℕ) :
    w031692 t ^ n = w031692 ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, w059144]
  | succ n ih => rw [pow_succ, ih, w061453, Nat.cast_succ, add_one_mul]

private lemma w077513 : w252347 (0 : ZMod p) = 1 :=
  Units.ext <| by simp [w146783, one_fin_two]

private lemma w249162 (s t : ZMod p) :
    w252347 s * w252347 t = w252347 (s + t) :=
  Units.ext <| by simp [w146783]

private lemma w930037 (t : ZMod p) (n : ℕ) :
    w252347 t ^ n = w252347 ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, w077513]
  | succ n ih => rw [pow_succ, ih, w249162, Nat.cast_succ, add_one_mul]

variable [Fact p.Prime]

private lemma w573603 {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : w031692 a ∈ K) (t : ZMod p) : w031692 t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [w955707, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma w225454 {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : w252347 a ∈ K) (t : ZMod p) : w252347 t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [w930037, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma w744273 {A : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A.det = 1)
    (hc : A 1 0 ≠ 0) :
    A = !![1, (A 0 0 - 1) / A 1 0; 0, 1] * !![1, 0; A 1 0, 1] *
      !![1, (A 1 1 - 1) / A 1 0; 0, 1] := by
  rw [det_fin_two] at hA
  have hb : A 0 1 = (A 0 0 * A 1 1 - 1) / A 1 0 := by
    field_simp
    linear_combination -hA
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb] <;> field_simp <;> ring

private lemma w956541 {K : Subgroup (GL (Fin 2) (ZMod p))}
    (hU : ∀ t, w031692 t ∈ K) (hL : ∀ t, w252347 t ∈ K) (s : GL (Fin 2) (ZMod p))
    (hs : GeneralLinearGroup.det s = 1) : s ∈ K := by
  have key (s : GL (Fin 2) (ZMod p)) (hs : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1)
      (hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 ≠ 0) : s ∈ K := by
    set A := (s : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hfac : s = w031692 ((A 0 0 - 1) / A 1 0) * w252347 (A 1 0) *
        w031692 ((A 1 1 - 1) / A 1 0) :=
      Units.ext (w744273 hs hc)
    rw [hfac]
    exact K.mul_mem (K.mul_mem (hU _) (hL _)) (hU _)
  have hs' : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa using congrArg Units.val hs
  by_cases hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · have w557112 := hs'
    rw [det_fin_two, hc, mul_zero, sub_zero] at w557112
    have h1 : ((w252347 1 * s : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
        ≠ 0 := by
      rw [Units.val_mul, w146783, mul_apply, Fin.sum_univ_two, hc]
      simpa using left_ne_zero_of_mul_eq_one w557112
    have h2 := key _ (by rw [Units.val_mul, det_mul, hs', w146783, det_fin_two_of]; ring)
      h1
    simpa using K.mul_mem (K.inv_mem (hL 1)) h2
  · exact key s hs' hc

private lemma w464155 (N : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    N * N = N.trace • N - N.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, det_fin_two] <;> ring

private lemma v959507 {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ^ p = 0) :
    N * N = 0 := by
  have hp := (Fact.out : p.Prime)
  have w557112 : N.det = 0 := by
    have h := congrArg det hN
    rw [det_pow, det_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hsq := w464155 N
  rw [w557112, zero_smul, sub_zero] at hsq
  have w462571 (k : ℕ) : N ^ (k + 1) = N.trace ^ k • N := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, hsq, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  have hk' := w462571 k
  rw [← hk, hN, eq_comm, smul_eq_zero] at hk'
  rcases hk' with h | h
  · rw [hsq, eq_zero_of_pow_eq_zero h, zero_smul]
  · rw [h, zero_mul]

private lemma w570490 {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hMp : M ^ p = 1)
    (hM1 : M ≠ 1) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ M *ᵥ v = v ∧ (∀ x, ∃ c : ZMod p, M *ᵥ x = x + c • v) ∧
      ∀ x, M *ᵥ x = x → ∃ c : ZMod p, c • v = x := by
  set N := M - 1 with hN
  have hMN (x : Fin 2 → ZMod p) : M *ᵥ x = x + N *ᵥ x := by simp [hN, sub_mulVec]
  have w291740 : N ^ p = 0 := by
    have h := add_pow_char_of_commute p (Commute.one_left N)
    rwa [hN, add_sub_cancel, hMp, one_pow, left_eq_add] at h
  have hNN := v959507 w291740
  obtain ⟨x, hx⟩ : ∃ x, N *ᵥ x ≠ 0 := by
    by_contra! h
    exact sub_ne_zero.mpr hM1 <| toLin'.injective <| LinearMap.ext fun x => by
      rw [toLin'_apply, h x, map_zero, LinearMap.zero_apply]
  set v := N *ᵥ x
  have hle : LinearMap.range (toLin' N) ≤ LinearMap.ker (toLin' N) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, toLin'_apply, toLin'_apply, mulVec_mulVec, hNN, zero_mulVec]
  have w573381 : Submodule.span (ZMod p) {v} ≤ LinearMap.range (toLin' N) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x, toLin'_apply N x⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (toLin' N)
  have h1 := Submodule.finrank_mono w573381
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_singleton hx] at h1
  rw [finrank_fin_fun] at hrank
  have w441061 : Submodule.span (ZMod p) {v} = LinearMap.ker (toLin' N) :=
    Submodule.eq_of_le_of_finrank_eq (w573381.trans hle) (by rw [finrank_span_singleton hx]; omega)
  have hmem (y : Fin 2 → ZMod p) (hy : N *ᵥ y = 0) : ∃ c : ZMod p, c • v = y := by
    rw [← Submodule.mem_span_singleton, w441061, LinearMap.mem_ker, toLin'_apply]
    exact hy
  refine ⟨v, hx, ?_, fun y => ?_, fun y hy => hmem y ?_⟩
  · rw [hMN, show N *ᵥ v = 0 by rw [mulVec_mulVec, hNN, zero_mulVec], add_zero]
  · obtain ⟨c, hc⟩ := hmem (N *ᵥ y) (by rw [mulVec_mulVec, hNN, zero_mulVec])
    exact ⟨c, by rw [hMN, hc]⟩
  · rwa [hMN, add_eq_left] at hy

private def w613269 (v w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![v 0, w 0; v 1, w 1]

private lemma w942558 (v w u : Fin 2 → ZMod p) :
    w613269 v w *ᵥ u = u 0 • v + u 1 • w := by
  ext i
  fin_cases i <;> simp [w613269, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma w743528 {v w : Fin 2 → ZMod p} (w573381 : v ≠ 0)
    (hw : ∀ c : ZMod p, w ≠ c • v) : (w613269 v w).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [w942558] at hu
  have hu1 : u 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero, smul_eq_zero] at hu
    exact hu0 (funext fun i => by fin_cases i <;> simp [hu.resolve_right w573381, h1])
  refine hw (-(u 0 / u 1)) (funext fun i => ?_)
  have hi := congrFun hu i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  field_simp
  linear_combination hi

private lemma w296499 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  toLin'.injective (LinearMap.ext fun u => by simpa using h u)

theorem w844172 (G : Subgroup (GL (Fin 2) (ZMod p))) (hdvd : p ∣ Nat.card G) :
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne (by rw [← hg, orderOf_one])
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  have hgp := pow_orderOf_eq_one g
  rw [hg] at hgp
  have hMp : M ^ p = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hgp]
    rfl
  have hM1 : M ≠ 1 := fun h => hg1 (Subtype.ext (Units.ext h))
  obtain ⟨v, w961853, w975856, w399197, hfix⟩ := w570490 hMp hM1
  by_cases w264725 : ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v
  · exact Or.inl ⟨v, w961853, w264725⟩
  refine Or.inr ?_
  push Not at w264725
  obtain ⟨h, hG, hw⟩ := w264725
  set H : Matrix (Fin 2) (Fin 2) (ZMod p) := (h : Matrix (Fin 2) (Fin 2) (ZMod p))
  set H' : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
  have w331155 : H * H' = 1 := Units.mul_inv h
  have w950742 : H' * H = 1 := Units.inv_mul h
  set w := H *ᵥ v
  obtain ⟨a, ha⟩ := w399197 w
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix w (by rw [ha, zero_smul, add_zero])
    exact hw c hc.symm
  obtain ⟨b, hb⟩ := w399197 (H' *ᵥ v)
  have w878389 : H *ᵥ (H' *ᵥ v) = v := by rw [mulVec_mulVec, w331155, one_mulVec]
  have w055743 : b ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix _ (by rw [hb, zero_smul, add_zero])
    have hvw : v = c • w := by rw [← w878389, ← hc, mulVec_smul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact w961853 (by simpa using hvw)
    exact hw c⁻¹ (by rw [hvw, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  have w228968 : (H * M * H') *ᵥ v = v + b • w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_add, w878389, mulVec_smul]
  have w362968 : H' *ᵥ w = v := by rw [show w = H *ᵥ v from rfl, mulVec_mulVec, w950742, one_mulVec]
  have w914762 : (H * M * H') *ᵥ w = w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w362968, w975856]
  have hQ := w743528 w961853 hw
  set Q := GeneralLinearGroup.mkOfDetNeZero _ hQ
  set K := G.comap (MulAut.conj Q).toMonoidHom
  have hconj {s k : GL (Fin 2) (ZMod p)} (hk : k ∈ G)
      (hs : w613269 v w * s = k * w613269 v w) : s ∈ K := by
    have hQs : Q * s = k * Q := Units.ext hs
    simpa [K, hQs] using hk
  have hU : w031692 a ∈ K := hconj g.2 <| w296499 fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w942558, w942558, mulVec_add,
      mulVec_smul, mulVec_smul, w975856, ha]
    simp [w947779, mulVec, dotProduct, Fin.sum_univ_two]
    module
  have hL : w252347 b ∈ K := hconj (G.mul_mem (G.mul_mem hG g.2) (G.inv_mem hG)) <|
    w296499 fun u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, w942558, w942558,
        show ((h * g * h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = H * M * H'
          from rfl, mulVec_add, mulVec_smul, mulVec_smul, w228968, w914762]
      simp [w146783, mulVec, dotProduct, Fin.sum_univ_two]
      module
  intro s
  have hs := w956541 (w573603 ha0 hU) (w225454 w055743 hL)
    (Q⁻¹ * s * Q)
    (by rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coeToGL_det, mul_one, inv_mul_cancel])
  simpa [K, mul_assoc] using hs

end w387988
