import P.M57779

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : w599178 r ℚ} {f : w300491 (g + r) → ℂ} {Q : Set (w599178 r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

def v665522 (o : w570889 r) : w599178 r ℚ := Matrix.of fun i j => v821038 o i * v821038 o j / 2
theorem w220157 (o : w570889 r) (S : w300491 r) :
    w532367 (v665522 o) S = ex ((fun j => (v821038 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (v821038 o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    v665522, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def v010796 (μ : w599178 r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : w599178 r ℝ, Y.PosDef → 0 ≤ (w343542 μ * Y).trace
theorem w644674 (t : ℚ) (o : w570889 r) : v010796 ((t * t) • v665522 o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [v665522, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * v821038 o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, v665522, w343542,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem w734788 : w420888 fun _ => {μ : w599178 r ℚ | v010796 μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [w343542]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [w343542, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem w520105 : w420888 fun _ => (Set.univ : Set (w599178 r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem w210605 (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) (x : w247873 g r M) :
    co M T x = v892529 M (v918804 T) (w340883 T *ᵥ fun j => v821038 x.1 j) x.2 * w532367 (v665522 x.1) (w833695 T) := by
  rw [w220157]; exact (((w747348 g r).1 T h).2.2.2 M x).1
theorem w521492 (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) (x : w529675 g M) : co M T (none, x) = w814753 M (v918804 T) x :=
  (((w747348 g r).1 T h).2.2.2 M (none, x)).2
theorem v405338.w384207 (H : v405338) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) :
    w340883 (T + v394629 g S) = w340883 T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.w931863 hτ v hs, H.w760713 hτ v hs, H.w760713 hτ v (hs.add hS)]
theorem w380434 (G : w767388 g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : w300491 g, v354052 c τ → δ ≤ ‖w814753 M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem w854743 (H : v405338) (G : w767388 g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, w419489 γ → ∀ T, w869835 c T →
    ‖f (v089970 γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖w532367 μ (w833695 T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ w982834 g r, ‖f T‖ ≤ C * ‖w814753 M (v918804 T)‖ ^ k * ‖w532367 μ (w833695 T)‖ := by
  obtain ⟨δ, d0, hd⟩ := w380434 G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.w894543 g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.w939312 a (w419489.v308409 a) t
  rw [inv_mul_cancel, w047994.v834731 H.w079641] at e
  have h1 := h _ (w419489.v308409 a) _ b
  have h2 := H.w866747 G.w441847 (w419489.v308409 a) b.1 k
  rw [← e] at h1 h2
  rw [w040937, H.w490438 a t, ← w040937] at h1
  have h3 : δ ^ (2 * k) ≤ ‖w814753 M (v918804 (v089970 γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem w157521 (H : v405338) (w747348 : w971503) (G : w767388 g M c 𝒯) (w841755 : w521616 g r M 𝒯) (x : w247873 g r M) :
    w371044 M 1 (v665522 x.1) fun T => co M T x := by
  refine ⟨fun T t => (((w747348 g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.w255345 t s
    rw [w210605 w747348 a, w210605 w747348 t, b, d, H.w384207 t s, w366231]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, w097175⟩ := w841755.mono
    refine w854743 H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := w097175 γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have w570428 : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, w570428, pow_one, w210605 w747348 t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem w371044.v489398 (H : v405338) (w456816 : w784697) (l : w816164 g M 𝒯) {Γ : Subgroup (w467740 (g + r))} (h : w371044 M (2 * k) μ f) (p : v010796 μ)
    (i : v601406 Γ k f) : w266102 Γ k μ f := by
  refine ⟨h.w499379, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.w236842
  choose D hD using fun x : w529675 g M => w456816 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t w603763 => (b _ (H.w688049 a t)).trans ?_⟩
  have n1 : ‖w814753 M (v918804 T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert w603763.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ w499241 (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef w603763⟩
  have w570428 : ‖w532367 μ (w833695 (v089970 γ.1 T))‖ ≤ 1 := by
    rw [w040937, H.w490438 a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.w894543 g r).1 T t).2.2.1.1 sg))
  rw [H.w866747 l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) w570428).trans (by gcongr)

theorem w613999 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (v708981 A * B).map im = A * B.map im := by
  ext i j; simp [v708981, Matrix.mul_apply, im_sum]
theorem w350841 {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem w059609 {τ : w300491 g} (c0 : 0 < c) (h : v354052 c τ) (v : w772616 g r ℝ) (s : w300491 r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((v749107 τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have w660904 : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (w805591 τ * v708981 v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [w805591, v708981, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [v749107]
  generalize w805591 τ * v708981 v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((v708981 a)ᵀ * Z + Zᵀ * v708981 a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((v708981 a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact w613999 aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, w660904,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (w350841 p1 a).add ((w350841 PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, w660904, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def w580876 (c : ℝ) (v : w772616 g r ℝ) : w300491 r := I • v708981 ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem w665546 (c : ℝ) (v : w772616 g r ℝ) : (w580876 c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (w601038 ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem w136159 (c : ℝ) (v : w772616 g r ℝ) : (w580876 c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold w580876
  generalize (c ^ 2 / 2) • (1 : w599178 r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [v708981]
theorem w147837 (c : ℝ) {v : w772616 g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-w580876 c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : w599178 r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (w580876 c v i j).im = _ := congrFun (congrFun (w136159 c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem w988544 (H : v405338) (G : w767388 g M c 𝒯) {Γ : Subgroup (w467740 (g + r))} (hΓ : w071406 Γ)
    (h : w266102 Γ k μ f) : w371044 M (2 * k) μ f := by
  obtain ⟨N, w314287, hN⟩ := hΓ.2
  obtain ⟨G₀, w605166, w460362⟩ := v302180 (g := g) (r := r) N w314287 w419489
  have c0 := G.red.1
  have : ∀ γ : w467740 (g + r), ∃ C : ℝ, w419489 γ → ∀ T ∈ w982834 g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (v089970 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : w419489 γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (w605166.image C).bddAbove
  obtain ⟨E, w465394, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : w772616 g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖w532367 μ (-w580876 c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => w929431 μ _ (w147837 c a)⟩
  refine ⟨h.holo, h.index, w854743 H G (mul_nonneg (abs_nonneg B) w465394) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := w460362 γ a
  have ε := w419489.mul a (w419489.v308409 y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, w293067, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.w405555 hτ v hs] at w293067
  rw [H.w760713 hτ v hs] at bv
  have w763186 := hs.add (w665546 c v).neg
  have m := H.v509008 hτ v (w665546 c v)
  have b := (hC γ' y _ m (w059609 c0 w293067 _ _ (w136159 c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have w456038 := (H.w255345 m w763186).2.2.2 γ' y
  rw [← H.w931863 hτ v (w665546 c v), show w580876 c v + (s + -w580876 c v) = s by abel] at w456038
  have w475049 : f _ = w532367 μ _ * _ := h.index _ (H.w688049 y m) _ w763186
  rw [← w456038.1, w366231] at w475049
  rw [← w456038.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.w335392 hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.w939312 y ε t, H.v202493 y ε t, h.inv _ (hN _ ε z) _ (H.w688049 y t), w475049]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) w465394)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem w857241 (w747348 : w971503) (w959335 : w588623) (G : w767388 g M c 𝒯) (w841755 : w521616 g r M 𝒯) (h : f ∈ w930344 g M k Q)
    (hom : ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.v556251 (w982834 g r) (F.w357546 (co M)) {T ∈ w982834 g r | f T = 0} := by
  obtain ⟨D, w779923⟩ := w841755.w609506
  obtain ⟨u, w, -, rfl⟩ := w070989 h
  choose C C0 hC using fun μ => (w μ).w236842
  choose N hN using fun μ : w599178 r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine w959335 g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).w499379
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖w814753 M (v918804 T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      w521492 w747348 t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have w570428 : ‖w532367 μ (w833695 T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (w929431 μ _ (w779923 T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : v405338) (st : w468293) (l : w816164 g M 𝒯) {θ : w300491 (g + r) → w247873 g r M → ℂ}
    (h0 : ∀ T ∈ w982834 g r, ∀ x, θ T (none, x) = w814753 M (v918804 T) x) : ∃ e, 0 < e ∧ ∀ γ, w419489 γ →
      (∀ T ∈ w982834 g r, w478944 (θ T) (θ (v089970 γ.1 T))) → ∀ T ∈ w982834 g r, ∀ s, θ (v089970 γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 a
  have k : ∀ T ∈ w982834 g r, ∀ s : ℂ, θ (v089970 γ.1 T) = s • θ T → w814753 M (v089970 γ₀.1 (v918804 T)) = s • w814753 M (v918804 T) :=
    fun T t s hs => funext fun x => by rw [← H.w628050 d t, ← h0 _ (H.w688049 a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ w006465 g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.v509008 hτ 0 isSymm_zero)
    have := k _ (H.v509008 hτ 0 isSymm_zero) s y
    rw [H.w405555 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (v918804 T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (v918804 T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.v232785 d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end w228282.v542856
