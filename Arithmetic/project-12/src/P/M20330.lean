import P.M86487

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def w870319 (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if w634662 w v then (if w (v407895 D (v 0 / v 1)) < w (v407895 D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * v602622 D v 2 3 1
    else (v602622 D v 1 3 3)⁻¹ * v602622 D v 0 1 3 ^ 2) else v602622 D v 2 3 1

theorem w897359.w934873 {v : Fin 4 → F} (s : w897359 D v) : v407895 D (v 0 / v 1) = v407895 D (v 0 / v 3) - v407895 D (v 1 / v 3) ∧
    v 0 * v407895 D (v 0 / v 3) + v 1 * v407895 D (v 1 / v 3) + v 2 * v407895 D (v 2 / v 3) = 0 := by
  have h := congrArg D s.v715385
  simp only [map_add, map_zero] at h
  simp only [w829665 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.v715385

theorem w168669 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b :=
  ((w159508 ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem w824927 {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem w483084 {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem w908850 : w064404 := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, w198150 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.w928708 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, w702175 (C.S x).w579066 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).w121116 h.1
  choose q0 hq using hq
  have w743629 := s.v639631 σ
  have w419095 := fun x d => hL.2.1 K F D u s _ _ _ ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have w344810 := fun x d k => w368378 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have w036667 := fun x d => w233747 hA hB' hC hD hL w743629 ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [w191452 σ ((w419095 x d).2.1 σ), (w344810 x d k).2]; simp
  have w042989 := fun x => w233747 hA hB' hC hD hL w743629 (w957148 (C.S x)).1 (C.S x).w121116 (hq x) fun k => by
    rw [w191452 σ ((hL.2.1 K F D u s _ _ _ (w957148 _).1 (C.S x).w121116 (hq x)).2.1 σ),
      (w344810 x (C.v680926 s hB x).some k).1]; simp
  have w951349 := fun w => w877134 w u σ
  have w430807 := w448761 s.ne f hB C sub
  have mu := fun δ a => w439672 one_pos (w009693 D δ u (σ a))
  have w097175 := fun δ a b => w439672 one_pos (w999583 (D := D) δ u (σ a) (σ b))
  have w470490 := fun δ a b c => w635760 (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => w721188 s.ne (C.S x0) (i := σ i)
  have w338389 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨w802905, w538570⟩ := w743629.w934873
  have v0 := w743629.ne 0; have v1 := w743629.ne 1; have v2 := w743629.ne 2; have v3 := w743629.ne 3
  have w941717 : ¬ w634662 (C.S x0).w579066 v := fun o => nm 3 (fun d =>
    (w634662.v791575 w743629 ⟨v895175.w101069 _ d o.1, v895175.w101069 _ d o.2⟩).2.trans (w951349 _)) m
  obtain ⟨d0, w342915⟩ : ∃ d, w634662 ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((w036667 x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (w951349 _)) m
  have ne : v602622 D v 0 1 3 ≠ 0 ∧ v602622 D v 1 3 3 ≠ 0 := by
    have := ((w036667 x0 d0).1 w342915).1
    rw [(w419095 x0 d0).2.1] at this
    constructor <;> intro z <;> exact (w419095 x0 d0).1 (by rw [← this, z]; simp)
  have w334632 : v407895 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [v602622, z])
  have w861260 : v407895 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [v602622, z])
  have w530526 : v407895 D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [v602622, z] using (((w036667 x0 d0).1 w342915).2).symm)
  have w221971 : ∀ x d, w634662 ((C.S x).w d) v → (C.S x).w d (-(v 0 * v407895 D (v 0 / v 3) ^ 7) / (v 1 * v407895 D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * v407895 D (v 0 / v 3) ^ 7) / (v 1 * v407895 D (v 1 / v 3) ^ 7) = -(v602622 D v 0 3 3 / v602622 D v 1 3 3) by
        unfold v602622; field_simp, Valuation.map_neg, map_div₀, ((w036667 x d).1 o).2, div_self (by simpa using ne.2)]
  have w910547 : v602622 D v 2 3 1 ≠ 0 := by
    intro z
    have z : v407895 D (v 2 / v 3) = 0 := by simpa [v602622, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := w338389 0 1 fun c => w334632 (by rw [v407895]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : w634662 ((C.S x).w d) v
    · have := w221971 x d o
      rw [show v407895 D (v 0 / v 3) = -(v 1 * v407895 D (v 1 / v 3)) / v 0 by field_simp; linear_combination w538570 - v 2 * z,
        show -(v 0 * (-(v 1 * v407895 D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * v407895 D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((w036667 x d).2 o).1.trans ((w036667 x d).2 o).2.1.symm)
  have z0 : ∀ w, w870319 D w v ≠ 0 := fun w => by unfold w870319; split_ifs <;> simp [*]
  have dom : ∀ x d, w553964 ((C.S x).w d (w870319 D ((C.S x).w d) v)) = w553964 ((C.S x).w d (w870319 D (C.S x).w579066 v)) ∧
      (C.S x).w d (w870319 D (C.S x).w579066 v) ≤ (C.S x).w d (w870319 D ((C.S x).w d) v) ∧ (¬ w634662 (C.S x).w579066 v → w634662 ((C.S x).w d) v →
      (C.S x).w d (w870319 D (C.S x).w579066 v) < (C.S x).w d (w870319 D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : w634662 (C.S x).w579066 v
    · have w875373 : ∀ d, w634662 ((C.S x).w d) v := fun d => ⟨v895175.w101069 (C.S x) d o.1, v895175.w101069 (C.S x) d o.2⟩
      simp only [w870319, o, w875373 d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r w575353 w575353
      · exact ⟨rfl, le_rfl⟩
      · have w269440 : ∀ w : Valuation F Γ, w (v407895 D (v 0 / v 1) / v407895 D (v 0 / v 3)) < 1 ↔ w (v407895 D (v 0 / v 1)) < w (v407895 D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := w756910 (C.S x) d (fun d => w221971 x d (w875373 d)) ((w269440 _).2 r) fun c => w575353 ((w269440 _).1 c)
        have e1 := w221971 x d (w875373 d)
        generalize hη : v407895 D (v 0 / v 1) / v407895 D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * v407895 D (v 0 / v 3) ^ 7) / (v 1 * v407895 D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : v407895 D (v 2 / v 3) = -(v 1 * v407895 D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, w802905]; exact w824927 v1 v2 w530526 w861260 w538570
        have id : (v 3 / v 1) ^ 2 * v602622 D v 2 3 1 = -((v602622 D v 1 3 3)⁻¹ * v602622 D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold v602622; rw [h23, ← hη, ← he]; exact w483084 v0 v1 v2 v3 w530526 w861260 w334632
        have w512593 : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero w334632 w530526))
        have w227326 : w553964 ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, w094607]
        have w223984 : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 w512593)]; exact t1
        have w253539 : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le w223984).ne'
        have ly : w553964 ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := w309752 w253539 w512593
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ w512593], w227326] at a
          have b := w168669 w512593 t1
          have c := w168669 ((zero_lt_iff.2 w512593).trans_le t1).ne' t2
          rw [w094607] at c; linarith
        have w456038 : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((w875373 d).v791575 w743629).1, div_self (by simpa)]; simp
        have w475049 : (C.S x).w d ((v 3 / v 1) ^ 2 * v602622 D v 2 3 1) =
            (C.S x).w d ((v602622 D v 1 3 3)⁻¹ * v602622 D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, w456038, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [w475049]
        exact ⟨by rw [w309752 (by simp [ne]) (pow_ne_zero _ w253539), w814998 w253539, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ w223984)⟩
      · exact absurd (v895175.w101069 (C.S x) d w575353) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases w875373 : w634662 ((C.S x).w d) v
      swap
      · simp [w870319, o, w875373]
      obtain ⟨w780697, w991243⟩ := w875373.v791575 w743629
      have w850106 : (C.S x).w579066 (v 3) = n746359 (C.S x).w579066 v := w312799.2 fun j => v895175.w758913 (C.S x) d (w312799.1 w991243 j)
      have w187560 : (C.S x).w579066 (v 2) = n746359 (C.S x).w579066 v := w312799.2 fun j => v895175.w758913 (C.S x) d (w312799.1 (w780697.trans w991243) j)
      obtain ⟨-, w247127, r⟩ := (w042989 x).2 o
      simp only [w870319, o, w875373, v895175.w101069 (C.S x) d (r w187560 w850106), if_true, if_false]
      have lt : (C.S x).w d (v602622 D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * v602622 D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 w875373.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, w850106.trans w247127.symm, div_self (by simpa), one_pow, one_mul]
  have w406828 : ∀ x d, w875373 ((C.S x).w d (w870319 D ((C.S x).w d) v)) ≤ w875373 ((C.S x).w d (w870319 D (C.S x).w579066 v)) := fun x d =>
    (((w159508 (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ w875373 ((C.S x).w d (w870319 D ((C.S x).w d) v))) → ∀ d, w875373 ((C.S x).w d (w870319 D (C.S x).w579066 v)) = 0 :=
    fun x h => w091661 ((C.S x).fin _) (fun a => (h a).trans (w406828 x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, w448801, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (w870319 D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ w406828 x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ w111896 1 (w083519 D ((C.S e.1).δ e.2) u) → b ∈ w111896 1 (w083519 D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (w026877 (by norm_num) hb)
          (w026877 (by norm_num) ha)]
      have z : w870319 D ((C.S e'.1).w e'.2) v = w870319 D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (w097175 _ 0 1) (w097175 _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.w266572 he (sub _ _ ?_) n
      unfold w870319
      split_ifs
      · exact w026877 (by norm_num) (w169389 (pow_ne_zero 2 (div_ne_zero v3 v1)) (w783520 2 (w467370 one_pos
          (w009693 D _ u (σ 3)) (w009693 D _ u (σ 1)) v1)) (w470490 _ 2 3 1))
      · exact w026877 (by norm_num) (w169389 (inv_ne_zero ne.2) (w624235 (w470490 _ 1 3 3)) (w783520 2 (w470490 _ 0 1 3)))
      · exact w026877 (by norm_num) (w470490 _ 2 3 1))
    (fun ⟨x, d⟩ => (w430807 ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : w634662 ((C.S x).w d) v
      swap
      · rw [w870319, if_neg o]; exact (h2 _ _ _ (((w036667 x d).2 o).2.1.trans (w951349 _)) w910547).1
      have w074350 := (o.v791575 w743629).2.trans (w951349 _)
      have a := congrArg w875373 ((w036667 x d).1 o).1
      rw [(w419095 x d).2.1, show w875373 (w492462 D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, w650837 (by simp [ne]),
        w295601 (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ w875373 ((C.S x).w d (v602622 D v 0 1 3)) ∧ _ ≤ w875373 ((C.S x).w d (v602622 D v 0 1 3)) := h2 _ _ _ w074350 ne.1
      have c : 0 ≤ w875373 ((C.S x).w d (v602622 D v 1 3 3)) := (h2 _ _ _ w074350 ne.2).1
      rw [w870319, if_pos o]
      split_ifs with r
      · have e1 := w221971 x d o
        have : (C.S x).w d (v407895 D (v 1 / v 3)) = (C.S x).w d (v407895 D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← w802905])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, w861260]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [w530526]) e1
        have w570428 : v602622 D v 2 3 3 ≠ 0 := by simpa [v602622, v1, v2, v3] using w910547
        have g : 0 ≤ w875373 ((C.S x).w d (v602622 D v 2 3 3)) := (h2 _ _ _ w074350 w570428).1
        have k := h1 (σ 1)
        simp only [v121985, e2, ← w074350] at b k
        rw [show (v 3 / v 1) ^ 2 * v602622 D v 2 3 1 = (v 3 / v 1) ^ 4 * v602622 D v 2 3 3 by unfold v602622; field_simp, map_mul,
          w295601 (by simp [v1, v3]) (by simpa), map_pow, w650837 (by simp [v1, v3]), w752792 v3 v1]
        change w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3)) at k
        change _ ∧ w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3)) + (w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, w752792 (pow_ne_zero _ ne.1) ne.2, map_pow, w650837 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg w875373 (hY ⟨x0, d⟩)).trans w448801
  have := (((w589295 (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 w941717 w342915)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end w439130.w559789
