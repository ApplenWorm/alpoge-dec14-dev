import P.M24443

noncomputable section

open MvPolynomial Matrix Submodule

namespace w675311.w181947

variable {N n : ℕ} {k A L J : Type} [CommRing k] [CommRing A] [Field L] [Algebra k L] {φ : A →+* L} {x : Fin N → L}

theorem v113546 (D : Derivation k L L) (h : ∀ c, D (φ c) = 0) (x : Fin N → L) (f : v288669 N A) :
    D (eval₂ φ x f) = ∑ i, eval₂ φ x (pderiv i f) * D (x i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q a b => simp only [eval₂_add, map_add, a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p j a =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, a, smul_eq_mul, eval₂_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ e => by simp [pderiv_X_of_ne e.symm]) (by simp)]
    simp

theorem w359264 {I : Ideal (v288669 N A)} (on : w662836 I φ x) (D : Derivation k L L) (h : ∀ c, D (φ c) = 0) :
    (fun i => D (x i)) ∈ v466447 I φ x := fun f m => by rw [← v113546 D h, on.2 f m, map_zero]

theorem w148029 [Fintype J] (g : w274341) {G : J → v288669 N A} {d : ℕ} (h : ∀ j, (G j).IsHomogeneous d) (on : w662836 (gen G) φ x) :
    x ∈ v466447 (gen G) φ x := by
  refine ((((g N A J G).1 L φ x).2 on).1 x).2 fun j => ?_
  have e := congrArg (eval₂Hom φ x) (h j).sum_X_mul_pderiv
  rw [map_nsmul, coe_eval₂Hom, on.2 (G j) (Ideal.subset_span ⟨j, rfl⟩), smul_zero, eval₂_sum] at e
  simpa only [eval₂_mul, eval₂_X, mul_comm] using e

theorem w672313 (D : Fin n → Derivation k L L) {l : Fin N} (h : x l ≠ 0) (S : Fin n → Fin N) :
    (of fun i j => (Fin.cons x (fun i m => D i (x m)) : Fin (n + 1) → Fin N → L) i ((Fin.cons l S : Fin (n + 1) → _) j)).det =
      x l ^ (n + 1) * (of fun i j => D i (x (S j) / x l)).det := by
  rw [← det_transpose, det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons (x l) fun i => D i (x l))
    (fun j => Fin.cons 0 fun i => x l * D i (x (S j) / x l)) : Fin (n + 1) → Fin (n + 1) → L))
    (Fin.cons 0 fun j => x (S j) / x l) 0 rfl, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by simp,
    ← det_transpose (of fun i j => D i _), pow_succ', mul_assoc, mul_assoc]
  · have := det_smul (of fun i j => D i (x (S j) / x l))ᵀ (x l)
    rw [Fintype.card_fin] at this
    rw [← this, add_zero, Fin.val_zero, pow_zero, one_mul]
    rfl
  · refine Fin.cases (Fin.cases (by simp) fun i => by simp) fun j => Fin.cases (by simp [h]) fun i => ?_
    have := (D i).leibniz (x l) (x (S j) / x l)
    rw [mul_div_cancel₀ _ h] at this
    simpa using this

variable {w : Fin (n + 1) → Fin N → L}

theorem v407508 {T : Fin (n + 1) → Fin N} (h : (of fun i j => w i (T j)).det ≠ 0) {y : Fin N → L} (m : y ∈ span L (Set.range w))
    (z : ∀ j, y (T j) = 0) : y = 0 := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun L).1 m
  obtain rfl : c = 0 := eq_zero_of_vecMul_eq_zero h (_root_.funext fun j => by simpa [vecMul, dotProduct] using z j)
  simp

theorem trans {w' : Fin (n + 1) → Fin N → L} (m : ∀ i, w' i ∈ span L (Set.range w)) :
    ∃ p : L, ∀ T : Fin (n + 1) → Fin N, (of fun i j => w' i (T j)).det = p * (of fun i j => w i (T j)).det := by
  choose P hP using fun i => (mem_span_range_iff_exists_fun L).1 (m i)
  refine ⟨(of P).det, fun T => ?_⟩
  rw [← det_mul]
  congr 1
  ext i j
  simp [← hP, mul_apply]

theorem v918387 {V : Type} [AddCommGroup V] [Module L V] [Module.Finite L V] (v : J → V) {m : ℕ}
    (h : Module.finrank L (span L (Set.range v)) = m) : ∃ S : Fin m → J, LinearIndependent L (v ∘ S) := by
  subst h
  obtain ⟨f, a, -, b⟩ := exists_fun_fin_finrank_span_eq L (Set.range v)
  choose S hS using a
  exact ⟨S, (_root_.funext hS : v ∘ S = f) ▸ b⟩

theorem v857391 [Fintype J] {c : ℕ} (M : Matrix J (Fin c) L) (h : ∀ y, M *ᵥ y = 0 → y = 0) :
    Module.finrank L (span L (Set.range M.row)) = c := by
  rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 h)]
  simp

theorem w783438 {c : ℕ} {M : Matrix (Fin c) (Fin c) L} (h : LinearIndependent L M.row) : M.det ≠ 0 :=
  ((isUnit_iff_isUnit_det M).1 (linearIndependent_rows_iff_isUnit.1 h)).ne_zero

theorem w270753 (h : LinearIndependent L w) {l : Fin N} (m : x ∈ span L (Set.range w)) (x0 : x l ≠ 0) :
    ∃ S : Fin n → Fin N, (of fun i j => w i ((Fin.cons l S : Fin (n + 1) → _) j)).det ≠ 0 := by
  have w702372 : (of w)ᵀ.row l ≠ 0 := fun e => x0 (by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun L).1 m
    have : ∀ i, w i l = 0 := congrFun e
    simp [this])
  have t : span L (Set.range (of w)ᵀ.row) = ⊤ := eq_top_of_finrank_eq ((v857391 _ fun y e => _root_.funext
    (Fintype.linearIndependent_iff.1 h y (_root_.funext fun j => by simpa [mulVec, dotProduct, mul_comm] using congrFun e j))).trans (by simp))
  obtain ⟨S, hS⟩ := v918387 (L := L) ((L ∙ (of w)ᵀ.row l).mkQ ∘ (of w)ᵀ.row) (m := n) (by
    have := (L ∙ (of w)ᵀ.row l).finrank_quotient_add_finrank
    rw [finrank_span_singleton w702372, Module.finrank_fin_fun, add_left_inj] at this
    rw [Set.range_comp, ← map_span, t, Submodule.map_top, range_mkQ, finrank_top, this])
  refine ⟨S, (det_transpose _).symm.trans_ne (w783438 ?_)⟩
  have : LinearIndependent L (Fin.cons ((of w)ᵀ.row l) ((of w)ᵀ.row ∘ S) : Fin (n + 1) → _) := by
    refine linearIndependent_finCons.2 ⟨.of_comp _ hS, fun e => w702372 ?_⟩
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun L).1 e
    have z := Fintype.linearIndependent_iff.1 hS c (by
      have := congrArg (L ∙ (of w)ᵀ.row l).mkQ hc
      rw [map_sum, mkQ_apply _ (row _ l), (Quotient.mk_eq_zero _).2 (mem_span_singleton_self _)] at this
      simpa only [map_smul, Function.comp_apply] using this)
    simp [← hc, z]
  convert this using 1
  ext j i
  cases j using Fin.cases <;> rfl

theorem w581994 [Fintype J] {T : Fin (n + 1) → Fin N} (h : (of fun i j => w i (T j)).det ≠ 0) (M : J → Fin N → L)
    (hM : ∀ y : Fin N → L, (∀ j, ∑ i, M j i * y i = 0) → y ∈ span L (Set.range w)) :
    ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), (of fun i j => M (ι i) (κ j)).det ≠ 0 ∧
      ∀ i, i ∈ Set.range κ ↔ i ∉ Set.range T := by
  have i0 : T.Injective := fun a b e => by_contra fun ne => h (det_zero_of_column_eq ne fun i => congrArg (w i) e)
  have c : (Finset.univ.image T)ᶜ.card = N - (n + 1) := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ i0, Finset.card_fin, Fintype.card_fin]
  have r : ∀ i, i ∈ Set.range (Finset.orderEmbOfFin _ c) ↔ i ∉ Set.range T := fun i => by simp
  have w674330 : Function.Injective (Finset.orderEmbOfFin _ c) := (Finset.orderEmbOfFin _ c).injective
  generalize (Finset.orderEmbOfFin _ c : Fin (N - (n + 1)) → Fin N) = κ at r w674330
  obtain ⟨ι, hι⟩ := v918387 _ (v857391 (of fun j i => M j (κ i)) fun y e => by
    have := v407508 h (hM (∑ i, Pi.single (κ i) (y i)) fun j => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      simpa [Pi.single_apply, mulVec, dotProduct] using congrFun e j) fun j => by
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun e => (r _).1 ⟨i, rfl⟩ ⟨j, e⟩) _
    ext i
    simpa [Pi.single_apply, w674330.eq_iff] using congrFun this (κ i))
  exact ⟨ι, κ, w783438 hι, r⟩

end w675311.w181947
