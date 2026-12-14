module
public import P.M35595
public import P.M23382
import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111
open w387988.w897473.w572141

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def v904895 (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    w795041 P (A l * A b)

private theorem w697714 (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem w760746 (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, w697714]

private theorem w767021 (𝓑 : v354052 F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, w760746, map_smul, 𝓑.w075722, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem w672716 (𝓑 : v354052 F K) {P : F[X][X]} {y : K}
    (hM : w887255 P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (v904895 P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (v904895 P A B).det * 𝓑.dual a =
      (∑ b, C ((v904895 P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have w814361 : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have w592256 : ∀ l b, aeval 𝓑.t (w795041 P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← w114019 hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, w760746, map_smul, smul_eq_mul, IntermediateField.coe_mul, w697714]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (v904895 P A B) with w357003
  have w262441 : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [w357003, RingHom.mapMatrix_apply, Matrix.map_apply, v904895, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, w592256, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have w637352 : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have w406952 : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [w262441, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [w637352 a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.w075722]
    split_ifs <;> simp
  have w557112 : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, w406952, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at w557112; exact pow_ne_zero _ w814361 w557112.symm
  have w909556 : aeval 𝓑.t (v904895 P A B).det = M.det := by
    rw [w357003, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← w909556, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [w406952, Matrix.mul_smul, Matrix.mul_one]
  have w322553 : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have w245237 : ∀ b, aeval 𝓑.t ((v904895 P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [w357003, ← RingHom.map_adjugate]; rfl
  rw [w909556, w637352 a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, w322553 b, w245237, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem w004104 (𝓑 : v354052 F K) {P : F[X][X]} {y : K} (hM : w887255 P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = w795041 P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← w114019 hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, w760746, map_smul, w767021, smul_eq_mul, IntermediateField.coe_mul,
    w697714, w697714, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem w389658 (hG : w767388 G) (hH : 0 ≤ H) {t y f : K} (h : v208099 F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ w890141 G g 1 H A ∧ w682051 G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.w016201 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.v269580 g)
  have w860464 : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have w119380 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (w318764 i j).trans w119380⟩⟩,
    ⟨w259668.trans hg, fun j => (w081617 j).trans w119380⟩, hAB⟩

private theorem w226301 (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : w890141 G g k H A) (w222776 : w682051 G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    v208099 F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, w222776.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (w222776.2 j).trans hc, hAB⟩

end Main

theorem w689926 : w673819 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM w295639 w795580 w774704 hd
  have hG : w767388 G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have w427098 : 0 ≤ v319926 P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w552000 _
  have w152520 : 0 ≤ H := w427098.trans w774704
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ w774704
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, w158926]; exact w427098
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, w158926]; exact w427098
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => w552000 _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => w552000 _) (mem_support_iff.mpr hi))
  have w143865 : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.w016201 k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact w795580.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, w222776, hAB⟩ := w389658 hG w152520 hb
    have w592256 := w114019 hM w295639 A
    have w133169 : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [w760746, map_smul, smul_eq_mul, IntermediateField.coe_mul, w697714]
    have w941284 : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr w143865.ne'
    have hB' : w682051 G g 2 H ((P.natDegree : F[X]) * B) :=
      w315167 hG w152520 (w795580.1.trans (hg1 1)) w222776
    have w326185 : w682051 G g 8 H (w795041 P A) := w197827 hG w152520 w295639 w143865 w795580 hPc hA
    have hA' : w890141 G g 10 H (C (P.natDegree : F[X]) * A - C (w795041 P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : w682051 G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          w135145 hG w152520 (w315167 hG w152520 (w795580.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : w682051 G g 9 H (if i = 0 then w795041 P A else 0) := by
          split_ifs
          · exact w135145 hG w152520 w326185 (by norm_num)
          · exact w844821 (by positivity)
        exact w429542 hG w152520 h1 h2
    refine w226301 w152520 (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr w143865.ne') hB)
      hA' (w135145 hG w152520 hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at w592256 hAB ⊢
    rw [← w592256, ← hAB, w133169, map_mul, map_natCast]
    field_simp
  · choose A B hB hA w222776 hAB using fun l => w389658 (G := G) hG w152520 (hω l)
    obtain ⟨w557112, w637352⟩ := w672716 𝓑 hM w295639 A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, w682051 G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => w161010 hG w152520 _ _ (hcard _) fun k _ => w222776 k
    have w577635 : w682051 G g 4 H (∏ k, B k) := w161010 hG w152520 _ _ (hcard _) fun k _ => w222776 k
    have hT : ∀ l b, w682051 G g 14 H (v904895 P A B l b) := by
      intro l b
      have h1 : w682051 G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        w174671 hG w152520 (hPe l) (hPe b)
      have h2 : w682051 G g 12 H (w795041 P (A l * A b)) :=
        w197827 hG w152520 w295639 w143865 w795580 hPc (w514206 hG w152520 (hA l) (hA b))
      simp only [v904895, Matrix.of_apply]
      exact w174671 hG w152520 (w135145 hG w152520 h1 (by norm_num)) h2
    have w592499 : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : w682051 G g 19 H (v904895 P A B).det := w670305 hG w152520 _ w592499 hT
    have hadj : ∀ b a, w682051 G g 19 H ((v904895 P A B).adjugate b a) :=
      w804892 hG w152520 _ w592499 hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((v904895 P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with w518302
    have hA' : ∀ a, w890141 G g 27 H (A' a) := by
      intro a
      refine w242771 hG w152520 _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : w682051 G g 21 H ((v904895 P A B).adjugate b a * ∏ k, B k) :=
        w174671 hG w152520 (hadj b a) (w135145 hG w152520 w577635 (by norm_num))
      have h2 : w682051 G g 23 H ((v904895 P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        w174671 hG w152520 h1 (w135145 hG w152520 (hPe b) (by norm_num))
      exact w029194 hG w152520 h2 (w257113 hG w152520 (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (v904895 P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := w637352
    refine ⟨fun a => w226301 w152520 (hG' 27 (by norm_num)) w557112 (hA' a)
      (w135145 hG w152520 hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := w004104 𝓑 hM w295639 A B A' (fun _ => (v904895 P A B).det) hAB hAB' l l' a
    have w808111 : w682051 G g 21 H (B l * B l') :=
      w174671 hG w152520 (w135145 hG w152520 (w222776 l) (k' := 19) (by norm_num))
        (w135145 hG w152520 (w222776 l') (k' := 19) (by norm_num))
    have hD : w682051 G g 38 H (B l * B l' * (v904895 P A B).det) :=
      w135145 hG w152520 (w174671 hG w152520 w808111 (w135145 hG w152520 hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have w821411 : w682051 G g 38 H (w795041 P (A l * A l' * A' a)) :=
      w197827 hG w152520 w295639 w143865 w795580 hPc (w514206 hG w152520
        (w257113 hG w152520 (w514206 hG w152520 (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.w495396 l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.v707039 le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := w830631 hG w152520 (mul_ne_zero (mul_ne_zero (hB l) (hB l')) w557112) hD w821411.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end w387988.w897473
