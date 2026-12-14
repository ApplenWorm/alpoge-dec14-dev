import P.M91117

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w424583 [IsAlgClosed K] [CharZero K] (hA : w833231) (hL : Loc) {v : Fin 4 → F} (s : w897359 D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : v090508 2 w δ) (fr : w702175 w δ q) (w575353 : w448512 D w δ q v 0)
    (r1 : w448512 D w δ q v 1) (o : w634662 w v) :
    (w (v602622 D v 0 1 3) * w (v602622 D v 1 3 3)) ^ 7 = w492462 D w δ v ∧ w (v602622 D v 0 3 3) = w (v602622 D v 1 3 3) := by
  have w419095 := hL.2.1 K F D v s w δ q h2 ap fr
  have w074350 := (o.v791575 s).2
  have a := hA hL K F D v s w δ q h2 ap fr (w074350 ▸ o.1) (w074350 ▸ o.2) w575353
  have b := hA hL K F D _ (s.v639631 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [w877134, ← w074350]; exact o.2)
    (by rw [w877134, ← w074350]; exact o.1) ((w191452 _ (w419095.2.1 _) 0).2 r1)
  rw [w216426, w216426, w419095.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [w593808 w s.ne 1 0] at b
  simp only [w535065 w074350] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => w419095.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem w803883 (hD : w294410) : w365096 := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m w450672
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, w198150 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.w928708 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, w702175 (C.S x).w579066 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).w121116 h.1
  choose q0 hq using hq
  have w743629 := s.v639631 σ
  have w419095 := fun x d => hL.2.1 K F D u s _ _ _ ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have w344810 := fun x d k => w368378 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (w957148 _).1 (C.S x).w121116 (hq x)
  have w214124 : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have w531197 : w875373 X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).w579066 _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).w342915]
  have w417174 : ∀ x d, w492462 D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => w089301 (w419095 x d).1 w214124
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans w531197.symm)
  have w293067 := fun x d k => (w191452 σ ((w419095 x d).2.1 σ) k).2 ((w344810 x d k).2.2 trivial)
  have w036667 := fun x d o => w424583 (w316556 hD) hL w743629 ((w957148 (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (w293067 x d 0)
    (w293067 x d 1) o
  have w350099 := fun x => hL.2.1 K F D _ w743629 _ _ _ (w957148 _).1 (C.S x).w121116 (hq x)
  have w543558 : ∀ x, w492462 D (C.S x).w579066 (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have w985925 : ∀ x d, w492462 D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((w419095 x d).2.1 σ).trans (w417174 x d)
  simp only [w985925] at w036667
  have w084346 := fun d => w593884 s.ne (C.S x0) d σ w450672
  replace w084346 := fun d => (w084346 d).trans_eq (w627610 _ u σ).symm
  replace w450672 := w450672.trans_eq (w627610 _ u σ).symm
  have w186449 := fun e => w143373 s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have w845128 := fun δ => w439672 one_pos (w393661 (D := D) δ u (σ 0) (σ 1))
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
  have w564077 := w743629.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).w579066 a = (C.S x).w579066 b := fun x d _ _ h =>
    le_antisymm (v895175.w758913 _ d h.le) (v895175.w758913 _ d h.ge)
  have units : ∀ x d, w634662 ((C.S x).w d) v → ¬ w634662 (C.S x).w579066 v → (C.S x).w579066 (v 0) = (C.S x).w579066 (v 1) →
      ∀ i, (C.S x).w579066 (v i) = n746359 (C.S x).w579066 v := fun x d o n e i => by
    have w850106 : (C.S x).w579066 (v 3) = n746359 (C.S x).w579066 v := w312799.2 fun j => v895175.w758913 _ d (w312799.1 (o.v791575 w743629).2 j)
    have w247127 : (C.S x).w579066 (v 1) = (C.S x).w579066 (v 3) := le_antisymm (w312799.1 w850106 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (w247127.trans w850106), w247127.trans w850106, (back x d (o.v791575 w743629).1).trans w850106, w850106]
  have w941717 : ¬ w634662 (C.S x0).w579066 v := fun o => nm 3 (fun d =>
    (w634662.v791575 w743629 ⟨v895175.w101069 _ d o.1, v895175.w101069 _ d o.2⟩).2.trans (w951349 _)) m
  obtain ⟨d0, w342915⟩ : ∃ d, w634662 ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((w959239 w743629 (hD K F D _ w743629 _ (w084346 d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (w951349 _)) m
  obtain ⟨w704652, w575353⟩ := hD K F D _ w743629 _ w450672
  have pu := (w959239 w743629 w704652).resolve_right fun p => w941717 ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 w342915 w941717 (pu.1.trans pu.2.symm)
  have ne : v602622 D v 0 1 3 ≠ 0 ∧ v602622 D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact w214124 (by rw [← (w036667 x0 d0 w342915).1, z]; simp)
  have w334632 : v407895 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [v602622, z])
  have w861260 : v407895 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [v602622, z])
  have w570589 : ∀ x d, w634662 ((C.S x).w d) v → (C.S x).w d (v407895 D (v 0 / v 1)) < (C.S x).w d (v407895 D (v 0 / v 3)) →
      (C.S x).w d (v407895 D (v 1 / v 3)) = (C.S x).w d (v407895 D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (v407895 D (v 1 / v 3)) = (C.S x).w d (v407895 D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← w802905])
      have b := (w036667 x d o).2
      simp only [v602622, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, w861260]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, w634662 ((C.S x).w d) v → (C.S x).w579066 (v602622 D v 0 1 3 * v602622 D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact w089301 (by simp [ne]) w214124 (by rw [← (w036667 x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [w531197, (C.S x).w342915])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (v602622 D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have w586492 : g ≠ 0 := by rw [hg]; simp [w564077, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have w779527 : (C.S x0).w579066 (v 2 + v 3) < n746359 (C.S x0).w579066 v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination w743629.v715385, Valuation.map_neg]
    have N : w623087 D (C.S x0).w579066 (v ∘ τ) := ⟨by rwa [w627610 _ v τ, o153732, w216426 _ v τ 0 1, w216426 _ v τ 2 3, t0, t1, t2, w823203, max_comm],
      by simpa [t0, t1, un] using w779527, by simpa [t0, t1, w823203, un] using w779527⟩
    have a := w401672 hL.2.1 (w743629.v639631 τ) (w957148 _).1 (C.S x0).w121116 (hq x0) N (fun i => (un _).trans (w877134 _ v τ).symm)
      (by rw [(w350099 x0).2.1, w543558, ← c0 x0 d0 w342915, w627610 _ v τ, map_mul, ← w535065 (un 3), ← w535065 (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (w848307 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt w450672) (zero_le'.trans_lt w450672))) zero_le' (by norm_num))
    obtain ⟨ρ, E, w873201, w680519, w277091⟩ := w293067 x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (w743629.v639631 τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [w873201, ← t0]) (.inl ⟨N, rfl⟩) (by convert w680519 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(w350099 x0).2.1]; exact (w350099 x0).1)) (pow_lt_one₀ zero_le' (w957148 _).1 (by norm_num)))
    rw [w971804 _ v τ, (w350099 x0).2.1, w543558] at a b
    rw [w971804 _ v ρ, w985925, w873201] at w277091
    simp only [Function.comp_apply, t0, t1, t2, w823203] at a b
    generalize w057948 D _ _ _ / v 2 = w465394 at a b
    have w075021 : ((C.S x0).w579066 ((∏ i, v i) ^ 2 / v 2) * (C.S x0).w579066 E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at w277091 ⊢
      exact w089301 (fun z => w214124 (w277091 ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) w214124 (by rw [← w277091, (C.S x0).size]) (by rw [w531197, (C.S x0).w342915])
    have c := (C.S x0).w579066.map_sub_lt (w093844 (b.trans_eq w075021.symm)) (w093844 (a.trans_eq w075021.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (v895175.w101069 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show v407895 D (v 3 / v 1) = -v407895 D (v 1 / v 3) by rw [w829665 v3 v1, w829665 v1 v3]; ring, Fin.prod_univ_four] at w277091
    obtain ⟨-, w704676⟩ := w570589 x0 d0 w342915 (v895175.w101069 _ d0 (w575353 un))
    have w417024 := (w342915.v791575 w743629).1
    have p := (w036667 x0 d0 w342915).1
    have w179563 : (v 0 + v 1) * v407895 D (v 1 / v 3) = -(v 2 * v407895 D (v 2 / v 3) + v 0 * v407895 D (v 0 / v 1)) := by
      rw [w802905]; linear_combination w538570
    have w338774 := w342915.2
    have p1 := pos ((C.S x0).w d0) v1; have w042049 := pos ((C.S x0).w d0) v3; have w978985 := pos ((C.S x0).w d0) w861260
    have pt := pos ((C.S x0).w d0) w334632
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (w277091.trans p.symm)
    rw [hg, ← w277091]
    unfold v602622 at eq ⊢
    generalize v407895 D (v 1 / v 3) = y at eq w179563 w978985 ⊢
    generalize v407895 D (v 2 / v 3) = z at eq w179563 ⊢
    generalize v407895 D (v 0 / v 1) = t at eq w179563 pt
    have := p1.ne'; have := w042049.ne'; have := w978985.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, w704676, w417024] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, w704676]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 w338774)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff w978985.ne', ← map_mul, w179563, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, w417024]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, w704676, w417024, eβ]
    field_simp
  let P := fun w : Valuation F Γ => w634662 w v ∧ w (v407895 D (v 0 / v 1)) < w (v407895 D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ w553964 (val e') = w553964 (val e) - l * w875373 (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ w111896 1 (w083519 D ((C.S e.1).δ e.2) u) → b ∈ w111896 1 (w083519 D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (w026877 (by norm_num) hb)
        (w026877 (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (w097175 _ 0 1) (w097175 _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.w266572 he (sub _ _ ?_) (by simp [w586492])
    rw [hg]
    exact w026877 (by norm_num) (w783520 7 (w169389 (pow_ne_zero 7 (div_ne_zero w564077 v3)) (w783520 7
      (w467370 one_pos (w393661 _ u (σ 0) (σ 1)) (w009693 D _ u (σ 3)) v3)) (w169389 (pow_ne_zero 2 ne.2)
      (w783520 2 (w470490 _ 1 3 3)) (w783520 6 (w467370 one_pos (w009693 D _ u (σ 3)) (w009693 D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (val e) := fun ⟨x, d⟩ => (w430807 ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (w186449 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [w875373]
      have w074350 := (p.1.v791575 w743629).2.trans (w951349 _)
      have c : 0 ≤ w875373 ((C.S x).w d (v602622 D v 1 3 3)) := (h2 _ _ _ w074350 ne.2).1
      have k := h1 (σ 1)
      rw [v121985, ← w074350] at k
      change w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ w875373 ((C.S x).w d (v 1)) - w875373 ((C.S x).w d (v 3)) at k
      change min (w875373 ((C.S x).w d (v 0))) (w875373 ((C.S x).w d (v 1))) ≤ w875373 ((C.S x).w d (v 0 + v 1)) at h4
      rw [(w570589 x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, w650837 (by simp [w586492]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        w295601 (by simp [w564077, v3]) (by simp [ne, v1, v3]), w295601 (by simp [ne]) (by simp [v1, v3]), w650837 (by simp [w564077, v3]),
        w650837 (by simp [ne]), w650837 (by simp [v1, v3]), w752792 w564077 v3, w752792 v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨w342915, v895175.w101069 _ d0 (w575353 un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have w180261 : w553964 ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, w094607]
  have w702372 : w553964 (val ⟨x0, d0⟩) = w553964 X := by simp only [val, if_pos p0]; rw [start, w309752 w214124 q0, w180261, add_zero]
  have w012489 : w875373 (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 w342915.2) (by norm_num)
    rw [w589295 one_ne_zero q0, w180261, w094607, w291038] at this
    simp only [val, if_pos p0]; rw [start, w295601 w214124 q0, w531197, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right w012489.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [w586492])
  have w747348 : w553964 X < w553964 (val e1) := by
    have : (w875373 (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast w012489
    rw [e, w702372]; nlinarith
  refine (C.max val (w553964 X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 w747348).elim fun Y y =>
    w012489.ne ((congrArg w875373 (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).w579066 := by
    by_contra k
    refine absurd (w168669 (a := (C.S x).w579066 (g ^ 7)) (b := X) (by simp [w586492]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := w570589 x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have w199571 : (C.S x).w579066 (v 0 + v 1) ≤ (C.S x).w579066 (v 1) := (C.S x).w579066.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : w634662 (C.S x).w579066 v
    · rw [← c0 x d p.1, show g = v602622 D v 0 1 3 * v602622 D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (v407895 D (v 1 / v 3) / v407895 D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold v602622; generalize v407895 D (v 1 / v 3) = y; generalize v407895 D (v 0 / v 1) = t at w334632 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 w199571))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ w334632)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have w314287 : n746359 (C.S x).w579066 v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have w855738 := w848307 (D := D) (C.S x).w579066 v 1 3
    rw [← w543558 x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self w314287, one_pow, mul_one,
      ← w535065 (un 3)]
    by_cases z : o153732 D (C.S x).w579066 v < f670928 D (C.S x).w579066 v
    · rw [(w350099 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [v081207, un 0, un 1, un 2, un 3, max_self, min_self, div_self w314287, one_pow, div_one]
      gcongr
    have nz : ¬ w381277 D (C.S x).w579066 v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (w743629.v639631 (Equiv.swap 1 i.succ)) _ (by rw [w627610]; exact w593884 w743629.ne _ d _ hi)).1
      rw [w877134, ← (p.1.v791575 w743629).2] at this
      fin_cases i
      · exact z (by rw [w694462, o153732, w216426 _ v _ 0 1, w216426 _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.v791575 w743629).1 ▸ p.1.1)).trans (p.1.v791575 w743629).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [w492462, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 w314287)).2
      (un 1 ▸ w199571)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left w855738) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨v895175.w101069 _ d' pc.1.1, v895175.w101069 _ d' pc.1.2⟩, v895175.w101069 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [w586492], by simp only [(C.S x).size]⟩,
    fun h => w091661 ((C.S x).fin _) h ((C.S x).sum _).le⟩

end w439130.w559789
