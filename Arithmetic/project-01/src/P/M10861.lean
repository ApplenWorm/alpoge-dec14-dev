import P.M51818

noncomputable section
open Matrix
namespace w675311.K
namespace w736679
variable {E L ι σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}

theorem w835024 {O : Subring L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem w763445 {O : Subring L} {M : Matrix ι σ L} {M' : Matrix σ τ L} (h : ∀ i j, M i j ∈ O) (h' : ∀ i j, M' i j ∈ O) (i j) : (M * M') i j ∈ O :=
  sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem w351105 {F : Subfield L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ F) (i j) : M⁻¹ i j ∈ F := by
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine mul_mem (inv_mem (w835024 (O := F.toSubring) h)) (w835024 (O := F.toSubring) fun a b => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, h a b]

def int (w173738 : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' a b := (v.map_mul _ _).trans_le (mul_le_one₀ a (v.nonneg _) b)
  one_mem' := v.map_one.le
  add_mem' a b := (w173738 _ _).trans (max_le a b)
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' a := (v.map_neg _).trans_le a

theorem w177947 {x y : L} (a : v x ≤ 1) (b : v y ≤ 1) (h : v (x * y) = 1) : v x = 1 ∧ v y = 1 := by
  rw [v.map_mul] at h
  constructor <;> nlinarith [v.nonneg x, v.nonneg y]

theorem w404154 {k : Matrix ι ι L} {k' : Matrix σ σ L} (h : w820074 v k) (h' : w820074 v k') : w820074 v (fromBlocks k 0 0 k') :=
  ⟨by rintro (i | i) (j | j) <;> simp [h.1, h'.1], by rw [det_fromBlocks_zero₂₁, v.map_mul, h.2, h'.2, one_mul]⟩
theorem w122868 : w820074 v (1 : Matrix ι ι L) := ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
theorem w533801 {k : Matrix ι ι L} (h : w820074 v k) : w820074 v kᵀ := ⟨fun i j => h.1 j i, by rw [det_transpose, h.2]⟩

omit [DecidableEq ι] [DecidableEq τ] in
theorem w312257 (X : Matrix ι σ L) (e : τ → ι) (h : ∀ i ∉ Set.range e, X i = 0) : w225675 v X = w225675 v (X.submatrix e id) := by
  have n : ∀ {ι : Type} (X : Matrix ι σ L), 0 ≤ w225675 v X := fun X => Real.iSup_nonneg fun _ => v.nonneg _
  refine le_antisymm (Real.iSup_le (fun I => ?_) (n _)) (Real.iSup_le (fun I => le_ciSup_of_le (Finite.bddAbove_range _) (e ∘ I) le_rfl) (n _))
  by_cases c : ∀ s, I s ∈ Set.range e
  · choose J w513829 using c
    obtain rfl : e ∘ J = I := funext w513829
    exact le_ciSup_of_le (Finite.bddAbove_range _) J le_rfl
  · obtain ⟨s, c⟩ := not_forall.1 c
    rw [det_eq_zero_of_row_eq_zero s (congrFun (h _ c)), v.map_zero]
    exact n _

theorem v452909 {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ (q : ℕ) (S' : Matrix ι (Fin q) E) (h' : Matrix (σ ⊕ Fin q) ι E),
    fromCols S S' * h' = 1 ∧ h' * fromCols S S' = 1 ∧ Nonempty (σ ⊕ Fin q ≃ ι) := by
  obtain ⟨N, c⟩ := (Submodule.span E (Set.range Sᵀ)).exists_isCompl
  let B := ((Module.Basis.span h).prod (Module.finBasis E N)).map (Submodule.prodEquivOfIsCompl _ _ c)
  have e : fromCols S (of fun i j => B (.inr j) i) = (Pi.basisFun E ι).toMatrix B := by
    ext i (j | j) <;> simp [Module.Basis.toMatrix_apply, B]
    exact (congrFun (congrArg Subtype.val (Module.Basis.span_apply h j)) i).symm
  exact ⟨_, _, B.toMatrix (Pi.basisFun E ι), e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _, e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    ⟨B.indexEquiv (Pi.basisFun E ι)⟩⟩

omit [DecidableEq ι] in
theorem v430934 {S : Matrix ι σ E} {S' : Matrix σ ι E} (h : S' * S = 1) : LinearIndependent E Sᵀ :=
  mulVec_injective_iff.1 (Function.LeftInverse.injective (g := S'.mulVec) fun x => by rw [mulVec_mulVec, h, one_mulVec])
theorem left {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ S' : Matrix σ ι E, S' * S = 1 := by
  obtain ⟨q, S', h', -, e, -⟩ := v452909 h
  exact ⟨h'.toRows₁, Matrix.ext fun i j => (congrFun (congrFun e (.inl i)) (.inl j)).trans (by simp [one_apply])⟩

variable (lo : v349236) (w173738 : IsNonarchimedean v)
include lo w173738
theorem w183657 {k : Matrix ι ι L} (h : w820074 v k) (S : Matrix ι σ L) : w225675 v (k * S) = w225675 v S := (((lo L ι σ Unit v w173738).1 k S 1).1 h).1
theorem w393052 {k : Matrix ι ι L} (h : w820074 v k) : w820074 v k⁻¹ := (((lo L ι ι Unit v w173738).1 k 1 1).1 h).2.1
theorem v253188 (S : Matrix ι σ L) (f : σ → ι) (h : ∀ i ∉ Set.range f, S i = 0) : w225675 v S = v (S.submatrix f id).det :=
  ((lo L ι σ Unit v w173738).1 1 S 1).2.2.2 f h
theorem w142498 (S : Matrix ι ι L) : w225675 v S = v S.det := v253188 lo w173738 S id fun i n => (n ⟨i, rfl⟩).elim

theorem w451289 (F : Subfield L) (η : σ ⊕ τ ≃ ι) {g : Matrix ι (σ ⊕ τ) L} (h : ∀ i j, g i j ∈ F) : ∃ (k : Matrix (σ ⊕ τ) (σ ⊕ τ) L) (a : _) (b : _) (c : _),
    g.submatrix η id = k * fromBlocks a b 0 c ∧ w820074 v k ∧ ∀ i j, k i j ∈ F := by
  obtain ⟨k, b, e, u, -, -, m⟩ := (lo L _ ι Unit v w173738).2 F (fun _ => ()) (Sum.elim 1 0) (g.submatrix η id) (fun _ _ n => (n rfl).elim) fun _ _ => h _ _
  refine ⟨k, b.toBlocks₁₁, b.toBlocks₁₂, b.toBlocks₂₂, ?_, u, fun i j => (m i j).1⟩
  rw [e, ← show b.toBlocks₂₁ = 0 from Matrix.ext fun i j => (m (.inr i) (.inl j)).2.2 one_pos, fromBlocks_toBlocks]

theorem w939375 (a : Matrix ρ ρ L) (b : Matrix ρ σ L) (X : Matrix ι σ L) (η : σ ⊕ τ ≃ ι) : w225675 v a * w225675 v X = w225675 v (fromBlocks a b 0 X) := by
  obtain ⟨k, x, y, z, e, u, -⟩ := w451289 lo w173738 ⊤ η (g := fromCols X 0) fun _ _ => trivial
  have e : X.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  have : (fromBlocks a b 0 X).submatrix (Sum.map id η) id = fromBlocks (1 : Matrix ρ ρ L) 0 0 k * fromBlocks a b 0 (fromRows x (0 : Matrix τ σ L)) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← e]
    ext (i | i) (j | j) <;> rfl
  rw [w312257 X η fun i n => (n (η.surjective i)).elim, w312257 _ (Sum.map id η) fun i n => (n (Function.surjective_id.sumMap η.surjective i)).elim,
    this, e, w183657 lo w173738 u, w183657 lo w173738 (w404154 w122868 u), w142498 lo w173738, v253188 lo w173738 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    v253188 lo w173738 _ (Sum.map id .inl) (by
      rintro (i | i | i) n
      exacts [(n ⟨.inl i, rfl⟩).elim, (n ⟨.inr i, rfl⟩).elim, funext (by rintro (j | j) <;> rfl)]), ← v.map_mul, ← det_fromBlocks_zero₂₁ a b]
  congr 2
  ext (i | i) (j | j) <;> rfl

theorem v757872 {M M' : Matrix ι (σ ⊕ τ) L} (η : σ ⊕ τ ≃ ι) (h : M'ᵀ * M = 1) : w225675 v M.toCols₁ * w225675 v M' = w225675 v M'.toCols₂ := by
  obtain ⟨k, x, y, z, e, u, -⟩ := w451289 lo w173738 ⊤ η (g := M) fun _ _ => trivial
  have s : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (X : Matrix ι ρ L), w225675 v X = w225675 v (X.submatrix η id) := fun X =>
    w312257 X η fun i n => (n (η.surjective i)).elim
  have e1 : M.toCols₁.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  obtain ⟨b, hb⟩ : ∃ b, b = kᵀ * M'.submatrix η id := ⟨_, rfl⟩
  have p : bᵀ * fromBlocks x y 0 z = 1 := by
    rw [hb, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← e, transpose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]
  rw [← fromBlocks_toBlocks b, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at p
  simp only [Matrix.mul_zero, add_zero] at p
  have q : b.toBlocks₁₂ = 0 := transpose_eq_zero.1 (by
    rw [← Matrix.mul_one b.toBlocks₁₂ᵀ, ← mul_eq_one_comm.1 p.1, ← Matrix.mul_assoc, p.2.2.1, Matrix.zero_mul])
  have d := congrArg det p.1
  rw [s, s M', s M'.toCols₂, e1, w183657 lo w173738 u, ← w183657 lo w173738 (w533801 u) (M'.submatrix η id), ← w183657 lo w173738 (w533801 u) (M'.toCols₂.submatrix η id), ← hb,
    show kᵀ * M'.toCols₂.submatrix η id = b.toCols₂ from hb ▸ rfl, w142498 lo w173738 b, v253188 lo w173738 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    v253188 lo w173738 _ .inr (by rintro (i | i) n; exacts [congrFun q i, (n ⟨i, rfl⟩).elim]), ← v.map_mul]
  rw [det_mul, det_transpose, det_one, mul_comm] at d
  exact congrArg v ((congrArg (x.det * det ·) (fromBlocks_toBlocks b).symm).trans (by
    simp only [q, det_fromBlocks_zero₁₂, ← mul_assoc, d, one_mul]; rfl))

omit w173738
variable [CharZero E] [IsAlgClosed L] {A : w613573 E L}
theorem w664444 (dl : w647463) {ι' σ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ'] [DecidableEq σ'] {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ι' ι' L}
    {g'' : A.P → Matrix ρ ρ L} (b : w651999 A g) (b' : w651999 A g') {S : Matrix ι σ E} {S' : Matrix ι' σ' E} {S'' : Matrix ρ τ E}
    (l : LinearIndependent E Sᵀ) (l' : LinearIndependent E S'ᵀ) (h : ∀ p, w225675 (A.v p) (g p * S.map (A.e p)) * w225675 (A.v p) (g' p * S'.map (A.e p)) =
      w225675 (A.v p) (g'' p * S''.map (A.e p))) : v957260 A g S + v957260 A g' S' = v957260 A g'' S'' := by
  have pos : ∀ {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {g : A.P → Matrix ι ι L} {S : Matrix ι σ E}, w651999 A g →
      LinearIndependent E Sᵀ → ∀ p, w225675 (A.v p) (g p * S.map (A.e p)) ≠ 0 := fun {ι σ _ _ _ _ g S} b l p => by
    obtain ⟨T, e⟩ := left l
    refine (((lo L ι σ Unit _ (A.w173738 p)).1 1 _ 1).2.2.1 (v430934 (S' := T.map (A.e p) * (g p)⁻¹) ?_)).ne'
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (b.1 p).isUnit, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨_, -, -, f⟩ := dl E L ι A g b
  obtain ⟨_, -, -, f'⟩ := dl E L ι' A g' b'
  rw [v957260, v957260, v957260, ← neg_add, ← finsum_add_distrib (f _ S l).2 (f' _ S' l').2]
  exact congrArg _ (finsum_congr fun p => by rw [← h, Real.log_mul (pos b l p) (pos b' l' p)])

omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] in
theorem v597811 (g : A.P → Matrix ι ι L) (S : Matrix ι (Fin 0) E) : v957260 A g S = 0 := by simp [v957260, w225675]
omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] [DecidableEq ρ] in
theorem w685942 {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ρ ρ L} {S : Matrix ι σ E} {S' : Matrix ρ σ E}
    (h : ∀ p, w225675 (A.v p) (g p * S.map (A.e p)) = w225675 (A.v p) (g' p * S'.map (A.e p))) : v957260 A g S = v957260 A g' S' := by simp only [v957260, h]
end w736679
open w736679

set_option maxHeartbeats 800000 in
theorem w846737 : v349236 → w647463 → v265390 → v265048 := by
  intro lo dl ex E L ι _ _ _ _ _ _ A g w774495 F hF
  obtain ⟨δ, w236842, w942729, hδ⟩ := dl E L ι A g w774495
  obtain ⟨N, ε, ε0, hN⟩ := ex E _ δ w236842 w942729
  obtain ⟨s, H, l, rfl⟩ : ∃ (s : ℕ) (H : Matrix ι (Fin s) E), LinearIndependent E Hᵀ ∧ LinearMap.range H.mulVecLin = N :=
    ⟨_, (of (N.subtype ∘ Module.finBasis E N))ᵀ, (Module.finBasis E N).linearIndependent.map' _ N.ker_subtype, (range_mulVecLin _).trans (by
      show Submodule.span E (Set.range (N.subtype ∘ Module.finBasis E N)) = N
      rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top])⟩
  replace hδ : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix ι σ E}, LinearIndependent E Sᵀ → v957260 A g S = δ (LinearMap.range S.mulVecLin) :=
    fun l => (hδ _ _ l).1.trans (congrArg δ (range_mulVecLin _).symm)
  obtain ⟨r, H', h', e1, e2, ⟨η⟩⟩ := v452909 l
  choose k a b c e u m using fun p => w451289 lo (A.w173738 p) (F p) η (g := g p * (fromCols H H').map (A.e p))
    (w763445 (O := (F p).toSubring) (hF p).2 fun i j => (hF p).1 _)
  have w450018 := fun p => Ne.isUnit fun z : (k p).det = 0 => by simpa [z] using (u p).2
  have dt : ∀ p, (k p).det * ((a p).det * (c p).det) * ((h'.map (A.e p)).submatrix id η).det = (g p).det := fun p => by
    rw [← det_fromBlocks_zero₂₁ _ (b p), ← det_mul, ← e, ← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.map_mul, e1,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, det_submatrix_equiv_self]
  have w807418 := fun p => mul_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul ((dt p).trans_ne (w774495.1 p))))
  have w379032 : {p | ¬ (w820074 (A.v p) (a p) ∧ w820074 (A.v p) (c p))}.Finite := (w774495.2.union (Set.finite_iUnion fun q : ι × (Fin s ⊕ Fin r) =>
      (A.fin (fromCols H H' q.1 q.2)).union (A.fin (h' q.2 q.1)))).subset fun p n => by_contra fun y => n (by
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt, not_not, Prod.forall] at y
    have i := w763445 (O := int (A.w173738 p)) (w393052 lo (A.w173738 p) (u p)).1 (M' := (g p * (fromCols H H').map (A.e p)).submatrix η id) fun i j =>
      w763445 (O := int (A.w173738 p)) y.1.1 (fun i j => (y.2 i j).1) _ _
    rw [e, nonsing_inv_mul_cancel_left _ _ (w450018 p)] at i
    have ia := fun x y => i (.inl x) (.inl y)
    have w912599 := fun x y => i (.inr x) (.inr y)
    have d := mul_mem (w835024 (M := a p) ia) (w835024 (M := c p) w912599)
    have := w177947 (w835024 ia) (w835024 w912599) (w177947 (u p).2.le d (w177947 (mul_mem (s := int (A.w173738 p)) (u p).2.le d)
      (w835024 (O := int (A.w173738 p)) fun i j => (y.2 _ i).2) ((congrArg _ (dt p)).trans y.1.2)).1).2
    exact ⟨⟨ia, this.1⟩, w912599, this.2⟩)
  have w925231 : w651999 A a := ⟨fun p => (w807418 p).1, w379032.subset fun p => mt And.left⟩
  have w910061 : w651999 A c := ⟨fun p => (w807418 p).2, w379032.subset fun p => mt And.right⟩
  have bi : w651999 A fun p => (a p)⁻¹ᵀ := ⟨fun p => by simpa using (w807418 p).1, w379032.subset fun p => mt fun y => w533801 (w393052 lo (A.w173738 p) y.1)⟩
  have tr : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (S : Matrix (Fin s ⊕ Fin r) σ E) p, w225675 (A.v p) (g p * (fromCols H H' * S).map (A.e p)) =
      w225675 (A.v p) (fromBlocks (a p) (b p) 0 (c p) * S.map (A.e p)) := fun S p => by
    rw [← w183657 lo (A.w173738 p) (u p) (_ * _), ← Matrix.mul_assoc, ← e, Matrix.map_mul, ← Matrix.mul_assoc, w312257 _ η fun i n => (n (η.surjective i)).elim]
    rfl
  have w015032 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix (Fin s) σ E}, LinearIndependent E Sᵀ →
      v957260 A a S = δ (LinearMap.range (H * S).mulVecLin) := fun {σ _ _ S} l' => by
    obtain ⟨T, t⟩ := left l
    obtain ⟨T', t'⟩ := left l'
    refine Eq.trans (w685942 fun p => ?_) (hδ (v430934 (S' := T' * T) (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, t, Matrix.one_mul, t'])))
    have := tr (fromRows S (0 : Matrix (Fin r) σ E)) p
    simp only [fromCols_mul_fromRows, fromRows_map, Matrix.map_zero _ (map_zero _), fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
    exact (this.trans (w312257 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]))).symm
  have sc : ∀ (n : ℕ) (S : Matrix (Fin r) (Fin n) E), LinearIndependent E Sᵀ → v957260 A c S ≤ -(ε / (r + 1)) * n := fun n S l' => by
    cases n with
    | zero => simp [v597811]
    | succ n =>
      obtain ⟨T', t'⟩ := left l'
      obtain ⟨q, -, -, -, -, ⟨θ⟩⟩ := v452909 l'
      have x := w664444 lo dl w925231 w910061 (g'' := g) (S'' := fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) (v430934 (Matrix.one_mul 1)) l' fun p => by
        rw [tr, w939375 lo (A.w173738 p) _ (b p * S.map (A.e p)) _ θ]
        simp [fromBlocks_map, fromBlocks_multiply]
      have t : fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 T' * h' * (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc h', e2]
        simp [fromBlocks_multiply, t']
      rw [w015032 (v430934 (Matrix.one_mul 1)), Matrix.mul_one, hδ (v430934 t)] at x
      have := (hN _).2 fun y : LinearMap.range (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S).mulVecLin ≤ _ => by
        have := Submodule.finrank_mono y
        rw [LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 (v430934 t)), LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 l)] at this
        simp at this
      have z : ((n + 1 : ℕ) : ℝ) ≤ r + 1 := by
        have := Fintype.card_congr θ
        simp only [Fintype.card_sum, Fintype.card_fin] at this
        exact_mod_cast (by omega : n + 1 ≤ r + 1)
      have := (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity))
      linarith
  have w641249 : ∀ {σ : Type} [Fintype σ] {n : ℕ} {S : Matrix (Fin s ⊕ Fin r) (Fin n) E} (f : σ → _), LinearIndependent E Sᵀ → (∀ i ∉ Set.range f, S i = 0) →
      LinearIndependent E (S.submatrix f id)ᵀ := fun {_ _ _ S} f l z => mulVec_injective_iff.1 fun x y q => mulVec_injective_iff.2 l (funext fun i => by
    by_cases w : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := w
      exact congrFun q j
    · simp [mulVec, z i w])
  refine ⟨s, r, _, h', fun p => (k p).submatrix η.symm id, fun p => (k p)⁻¹.submatrix id η.symm, a, b, c, ε / (r + 1), e1, e2, by positivity,
    fun p => ⟨?_, ?_, ?_, fun i j => ⟨(u p).1 _ _, (w393052 lo (A.w173738 p) (u p)).1 _ _, m p _ _, w351105 (m p) _ _⟩⟩, w910061, fun n S l' _ => sc n S l',
    ⟨fun p => by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero (bi.1 p) (w910061.1 p), w379032.subset fun p => mt fun y => w404154 (w533801 (w393052 lo (A.w173738 p) y.1)) y.2⟩,
    fun n S l' z => ?_, fun n S l' z => ?_, fun x y => ?_⟩
  · exact Matrix.ext fun i j => Eq.trans (by simp) (congrFun (congrFun (e p) (η.symm i)) j)
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ (w450018 p), submatrix_one_equiv]
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ (w450018 p), submatrix_id_id]
  · have l1 := w641249 _ l' z
    obtain ⟨q, S', Q, w087246, w105579, ⟨θ⟩⟩ := v452909 l1
    have lq : LinearIndependent E Qᵀᵀ := v430934 (S' := (fromCols _ S')ᵀ) (by rw [← transpose_mul, w105579, transpose_one])
    have x := w664444 lo dl bi w925231 (g'' := a) (S'' := Qᵀ.toCols₂) l1 lq fun p => v757872 lo (A.w173738 p) (M := (a p)⁻¹ᵀ * (fromCols (S.submatrix .inl id) S').map (A.e p)) θ (by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a p)ᵀ, ← transpose_mul, nonsing_inv_mul _ (w807418 p).1.isUnit, transpose_one, Matrix.one_mul,
        ← transpose_map, transpose_transpose, ← Matrix.map_mul, w105579, Matrix.map_one _ (map_zero _) (map_one _)])
    rw [w015032 lq, w015032 (S := Qᵀ.toCols₂) (lq.comp _ Sum.inr_injective), mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (mulVec_surjective_iff_exists_right_inverse.2 ⟨(fromCols _ S')ᵀ, by rw [← transpose_mul, w087246, transpose_one]⟩))] at x
    refine le_of_eq_of_le (b := v957260 A (fun p => (a p)⁻¹ᵀ) (S.submatrix .inl id)) (w685942 fun p => ?_)
      (by linarith [(hN (LinearMap.range (H * Qᵀ.toCols₂).mulVecLin)).1])
    have z : ∀ i, S (.inr i) = 0 := fun i => z _ (by simp)
    refine (w312257 _ .inl ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [(n ⟨i, rfl⟩).elim, funext fun j => by simp [mul_apply, z]]
  · refine le_of_eq_of_le (w685942 fun p => ?_) (sc n _ (w641249 _ l' z))
    have z : ∀ i, S (.inl i) = 0 := fun i => z _ (by simp)
    refine (w312257 _ .inr ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [funext fun j => by simp [mul_apply, z], (n ⟨i, rfl⟩).elim]
  · have p : ¬ δ (LinearMap.range H.mulVecLin) ≤ 0 := fun p => y fun n S l' _ => by
      rw [hδ l', zero_mul]; exact (hN _).1.trans p
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> rintro rfl <;> refine p ?_
    · rw [← hδ l, v597811]
    · rw [hδ (v430934 (Matrix.one_mul 1)), mulVecLin_one, LinearMap.range_id] at x
      rwa [LinearMap.range_eq_top.2 (mulVec_surjective_iff_exists_right_inverse.2 ⟨h'.toRows₁, Eq.trans (Matrix.ext fun i j => by simp [mul_apply]) e1⟩)]

end w675311.K
