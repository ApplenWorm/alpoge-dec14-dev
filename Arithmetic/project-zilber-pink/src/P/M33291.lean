import P.M37141
import P.M49056

set_option autoImplicit false
noncomputable section
namespace w581521.w701186
open w581521.v974137.T w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 MvPolynomial

theorem w454723 : w681509 := fun T => ⟨fun _ => w766155, w197325 T, fun s g h => by
  have k : ∀ s : ℂˣ, s.1 ∈ w340002 → ∃ Φ : T.R →ₐ[w340002] T.R, ∀ x f, T.ev x (Φ f) = T.ev (s • x) f := fun s h =>
    ⟨((Polynomial.aeval (algebraMap w340002 T.R ⟨s, h⟩)).restrictScalars w340002).comp T.w868153, fun x f => by
      simpa [w075451] using (Polynomial.eval₂_at_apply (p := T.w868153 f) (T.ev x : T.R →+* ℂ) (algebraMap w340002 T.R ⟨s, h⟩)).symm⟩
  obtain ⟨Φ, a⟩ := k s h
  obtain ⟨Ψ, b⟩ := k s⁻¹ (by simpa using h)
  exact ⟨(AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun f => w652441 fun x => by simp [a, b]) (AlgHom.ext fun f => w652441 fun x => by
    simp [a, b])).trans (T.ρ g⁻¹), fun x f => (w001073 _ _ _).trans (by rw [inv_inv]; exact a _ _)⟩⟩
theorem w733006 : w211167 := fun T m V p ⟨hp, K, π, s, _, h⟩ => ⟨h.w290733, fun f => ⟨h.den hp f, h.w733006, fun i => by
  classical
  by_cases w085608 : f = 0
  · exact ⟨1, fun w _ _ => by simp [w085608]⟩
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  have w929975 := fun n => h.v308409 (c n).1 ((c n).2 (integralClosure (m.A V ⊤) T.R).toSubring fun g r => m.w772772 r i)
  have top : (⟨_, w929975 P.natDegree⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ := fun z => (Ideal.ne_top_iff_one _).1 h.w844389.ne_top
    ((Subtype.ext a.coeff_natDegree : (⟨_, w929975 P.natDegree⟩ : m.A V ⊤) = 1) ▸ z)
  have ex : ∃ n, (⟨_, w929975 n⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ := ⟨_, top⟩
  obtain ⟨j, w630743, w367541⟩ : ∃ j, (⟨_, w929975 j⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ ∧ ∀ n < j, (⟨_, w929975 n⟩ : m.A V ⊤) ∈ m.v657442 V ⊤ :=
    ⟨_, Nat.find_spec ex, fun _ l => not_not.1 (Nat.find_min ex l)⟩
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mt (w367541 _) top))
  rw [Polynomial.eval_eq_sum_range, e, add_assoc, Finset.sum_range_add, add_eq_zero_iff_eq_neg] at b
  choose N hN using fun n : Fin j => show (⟨_, w929975 n⟩ : m.A V ⊤) ∈ (Ideal.span {(p : m.A V ⊤)}).radical by
    rw [Ideal.radical_eq_sInf]
    exact Ideal.mem_sInf.2 fun {q} ⟨l, _⟩ => h.w225901 hp q (l (Ideal.subset_span rfl)) (w367541 n n.2)
  refine ⟨j * ∑ n, N n, fun w u l => ?_⟩
  have z : 0 < w.valuation (T.ι f) := by simpa [zero_lt_iff] using w085608
  have le := fun a => (w.valuation_le_one_iff _).2 (u a).1
  have u1 : w.valuation (T.ι (P.coeff (j + 0) * f ^ (j + 0))) = w.valuation (T.ι f) ^ j := by
    rw [add_zero, map_mul, map_mul, u.v791575 w630743, one_mul, map_pow, map_pow]
  have e2 := congrArg (fun y => w.valuation (T.ι y)) b
  simp only [map_neg, Valuation.map_neg, map_sum] at e2
  rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_range.2 k.succ_pos) fun n r => by
    rw [u1, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (le ⟨_, w929975 _⟩)).trans_lt (pow_lt_pow_right_of_lt_one₀ z l (by simp at r; omega)), u1] at e2
  by_contra! q
  refine (Valuation.map_sum_lt _ (pow_pos z j).ne' fun n r => lt_of_pow_lt_pow_left₀ (∑ n, N n) zero_le ?_).ne e2
  obtain ⟨d, t⟩ := Ideal.mem_span_singleton.1 (hN ⟨n, Finset.mem_range.1 r⟩)
  replace t : P.coeff n ^ _ = p * d.1 := congrArg Subtype.val t
  rw [← pow_mul, map_mul, map_mul, map_pow, map_pow]
  refine ((pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' (pow_le_one' l.le _)) _).trans ((pow_le_pow_of_le_one zero_le (le ⟨_, w929975 n⟩)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨n, Finset.mem_range.1 r⟩))).trans ?_)).trans_lt q
  rw [← map_pow, ← map_pow, t, map_mul, map_mul, map_natCast]
  exact mul_le_of_le_one_right' (le d)⟩, fun w u => h.val u⟩
theorem v456095 : w021657 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => ⟨fun o l e _ a _ => h.v456095 hp o l e a, fun l _ _ => h.w686654 l⟩
theorem w050328 : w193571 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ => h.w050328 hp
theorem star : w907405 := fun _ _ _ _ ⟨hp, _, _, _, _, h⟩ _ _ _ _ l e a b c d i j k _ => h.star hp l e a b c d i j k
theorem w035035 : w150369 := fun T m m' V p g ⟨hp, _, _, _, _, h⟩ k => ⟨fun x c => w361497.2 (by
    simpa only [RingHom.coe_coe, w001073, inv_inv] using h.w481399 hp k (T.ev x : T.R →+* ℂ) V (fun c => by simp) c.1 c.2),
  fun w u => h.w481399 hp k T.ι w u.w220534 (fun i => (u ⟨_, m.w643224 V i⟩).1) (h.w291283 u)⟩
theorem w053627 : w785010 := fun T m m' V p g A A' can d d' le le' w368920 et' c c' k => by
  have w456038 : ∀ x, m.w300491 V x → ∃ s : ℂˣ, m'.w300491 V (s • g • x) := fun x a => (k x).1 ⟨1, by simpa using a⟩
  have w475049 : ∀ x, m'.w300491 V x → ∃ s : ℂˣ, m.w300491 V (s • g⁻¹ • x) := fun x a => (k _).2 ⟨1, by simpa using a⟩
  have w747348 := (w035035 T m m' V p g d fun x _ => w456038 x).2
  have w583709 := (w035035 T m' m V p g⁻¹ d' fun x _ => w475049 x).2
  obtain ⟨-, _, _, _, -, h⟩ := d
  obtain ⟨-, _, _, _, -, h'⟩ := d'
  have a := h.w578897 can h' le w368920 c w747348
  have b := h'.w578897 can h le' et' (by simpa using c') w583709
  exact w971319 a (by simpa using b) (fun x t => w339342 a (by simpa using b) t (w456038 x t).choose_spec)
    fun x t => w339342 b a t (w475049 x t).choose_spec
theorem w548916 : w019460 := fun T m m' V K π s π' s' p g can hp d d' h h' A _ le le' w368920 et' =>
  w053627 T m m' V p g A _ can ⟨hp, K, π, s, d, h⟩ ⟨hp, K, π', s', d', h'⟩ le le' w368920 et' (fun a r => le' ⟨a, r, rfl⟩) (by
    rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using le r)

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem w770691 (h : w274932 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : w274932 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem w594107 (k : ∀ p V, P p V) : w274932 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem w283471 (h : w274932 P) (k : w274932 Q) : w274932 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem w858985 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, w274932 (P i)) : w274932 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
theorem w152416 {c : ℂ} (h : IsAlgebraic ℚ c) : w274932 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V l => ?_⟩
  have := (V.valuation_le_one_iff _).2 (w810138.w557246.w566179 V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, w290551 V a l b, one_mul,
    V.valuation_le_one_iff] at this
variable {T : w534253} (m : T.w558391)
theorem w104249 {f : T.R} (h : f ∈ T.v062926 m.Γ) : w274932 fun _ V => f ∈ m.A V ⊤ := by
  replace h := (m.full f).1 h
  induction h using Algebra.adjoin_induction with
  | mem x a => exact w594107 fun _ _ => Subring.subset_closure (.inr a)
  | algebraMap c => exact w770691 (w152416 (mem_algebraicClosure_iff.1 c.2)) fun _ _ _ _ => m.w320738
  | add a b _ _ i j => exact w770691 (w283471 i j) fun _ _ _ _ k => add_mem k.1 k.2
  | mul a b _ _ i j => exact w770691 (w283471 i j) fun _ _ _ _ k => mul_mem k.1 k.2
theorem w009661 (f : T.R) : w274932 fun _ V => IsIntegral (m.A V ⊤) f :=
  let ⟨P, a, b, c⟩ := m.v294300 f
  w770691 (w858985 fun n : P.support => w104249 m (c n).1) fun _ _ _ _ k => w568820 _ a (fun n => by
    by_cases q : n ∈ P.support
    exacts [k ⟨n, q⟩, Polynomial.notMem_support_iff.1 q ▸ zero_mem _]) b
theorem w715083 (m' : T.w558391) (g : T.G) : w274932 fun _ V => (∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) ∧ ∀ x, m.w300491 V x → m'.w300491 V (g • x) := by
  obtain ⟨A, l, fx⟩ := m.w668241 fun c : m'.χ => T.ρ g⁻¹ (m'.v454453 c)
  choose N hN using fun c : m.χ => m.w570589 l.op _ (Set.range_subset_iff.2 fx) (w409063 A).one_mem (fun x q => by
    obtain ⟨c, k, n⟩ := ((m'.w715738 _).1 ⟨g • x, rfl⟩).1
    exact absurd (by simpa only [RingHom.coe_coe, w001073, inv_inv] using q _ ⟨⟨c, k⟩, rfl⟩) ((m'.w168800 (T.ev (g • x) : T.R →+* ℂ)).2 n)) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine w770691 (w283471 (w858985 fun j => w009661 m _) (w858985 fun c => w858985 fun c' => w009661 m (a c c'))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => ?_⟩
  have v := fun f => m.w082776 (f := f) (K := ⊤) (T.ev x : T.R →+* ℂ) V (m.w321603 z)
  have z' : ∀ j, T.ev (g • x) (m'.z j) ∈ V := fun j => by simpa only [RingHom.coe_coe, w001073, inv_inv] using v _ (i j)
  refine ⟨z', by_contra fun n => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x), w001073, inv_inv] at this
  exact (Valuation.map_sum_lt _ one_ne_zero fun c' _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
    ((V.valuation_le_one_iff _).2 (v _ (j _ c'))) zero_le (lt_of_le_of_ne ((V.valuation_le_one_iff _).2
      (m'.w321603 (K := ⊤) z' _ (m'.w583846 V _))) fun e => n ⟨_, c'.2, e⟩))).ne this
theorem w092776 {S : Set T.R} {f : T.R} (h : (T.ev · f) ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) : f ∈ Submodule.span w340002 S := by
  obtain ⟨b, -, e, i⟩ := exists_linearIndependent w340002 S
  rw [← e]
  by_contra n
  refine (T.ind _ (LinearIndepOn.id_insert i n)).notMem_span_of_insert (mt (Submodule.subset_span ·) n) (Submodule.span_le.2 ?_ h)
  rintro _ ⟨a, r, rfl⟩
  exact (Submodule.span_le (p := ((Submodule.span ℂ ((fun f x => T.ev x f) '' b)).restrictScalars w340002).comap (LinearMap.pi fun x => (T.ev x).toLinearMap))).2
    (fun y t => Submodule.subset_span ⟨y, t, rfl⟩) (e.ge (Submodule.subset_span r))
end
theorem w124419 : w830746 := fun T m m' => ⟨fun g => w770691 (w283471 (w715083 m m' g) (w715083 m' m g⁻¹)) fun _ _ _ _ ⟨a, b⟩ =>
  w971319 a.1 (by simpa using b.1) a.2 b.2, fun x r => by
  obtain ⟨c, k, n⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  exact w770691 (w858985 fun i => w283471 (w152416 (w873009 r (m.z i))) (w152416 (w873009 r (m.z i)).inv)) fun _ V _ _ h =>
    w074953.2 ⟨fun i => (h i).1, c, k, fun i q => (w626910 V (h i).1).2 fun z => ((v599491 V).1 z).elim (n i q) fun z => z (h i).2⟩⟩

theorem w375114 (p1 : w810138.F.w047994) (w586492 : w810138.F.w579015) (ib : w063370) : w675701 := by
  intro T m ι _ _ j f u C w271445 f1 u1 hC
  classical
  let r : m.κ ⊕ Option ι → T.R := Sum.elim m.z fun o => o.elim f u
  obtain ⟨A, l, fx⟩ := m.w668241 r
  have w986238 : ∀ x P, eval (fun a => T.ev x (r a)) (map (algebraMap w340002 ℂ) P) = T.ev x (aeval r P) := fun x P => by
    rw [eval_map, ← aeval_def, comp_aeval_apply]
  haveI := RingHom.ker_isPrime (aeval (R := w340002) r)
  obtain ⟨P₀, a0, w277002⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := map (algebraMap w340002 ℂ)) (RingHom.ker (aeval (R := w340002) r))).1
    (le_antisymm (fun Q q => w766155 fun x => (w986238 x Q).symm.trans ((Ideal.map_le_iff_le_comap (K := RingHom.ker
      (eval fun a => T.ev x (r a)))).2 (fun R z => (w986238 x R).trans (by rw [show aeval r R = 0 from z, map_zero])) q)) Ideal.le_comap_map)
  obtain ⟨η, w305028, w449444⟩ := w586492 _ P₀ w810138.F.w340002 a0 ((Algebraic.countable ℚ ℂ).mono fun x a => mem_algebraicClosure_iff.1 a)
  have pt : ∀ x, (fun a => T.ev x (r a)) ∈ zeroLocus ℂ (w810138.F.w071643 w810138.F.w340002 η) := fun x =>
    (Ideal.span_le (I := RingHom.ker (eval _))).2 fun Q ⟨q, e⟩ => by
      obtain ⟨R, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ)).2 fun a k =>
        let ⟨d, _, k⟩ := mem_coeffs_iff.1 k; ⟨⟨_, q d⟩, k.symm⟩
      exact (w986238 x R).trans (by rw [show aeval r R = 0 from w277002.le (w449444 _ q e), map_zero])
  obtain ⟨x₀⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (w766155 (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, k, n⟩ := ((m.w715738 _).1 ⟨x₀, rfl⟩).1
  replace n := (m.w168800 (T.ev x₀ : T.R →+* ℂ)).2 n
  let b : MvPolynomial (m.κ ⊕ Option ι) ℂ := ∏ i ∈ c.support, X (.inl i) ^ c i
  have w779527 : ∀ x, eval (fun a => T.ev x (r a)) b = T.ev x (m.v454453 c) := fun x => by simp [b, r, w558391.v454453, Finsupp.prod]
  obtain ⟨Q, w087246, w105579⟩ := ib _ (w810138.F.w071643 w810138.F.w340002 η) (X (.inr none) * b) b (Set.range fun i => .inr (some i))
    ((p1 _ _ η).1 (inferInstanceAs (IsAlgClosed w340002))) (fun z => n ((w779527 x₀).symm.trans (pt x₀ b z))) fun B => ⟨|C| * |B|, fun y w223984 y2 w501625 => by
      obtain ⟨x, e⟩ := m.w809121 (aeval r) (aeval y) l.op (fun P => (Algebra.adjoin_le (S := w409063 A) (Set.range_subset_iff.2 fx))
        ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => (aeval_map_algebraMap ℂ y P).symm.trans (w223984 _
          (Ideal.subset_span ⟨fun d => by rw [coeff_map]; exact Subtype.property _, w305028 _ (w277002.ge z)⟩))) (fun i => X (.inl i))
        (fun i => aeval_X _ _) ⟨c, k, fun i q z => y2 (by
          rw [map_prod]
          exact Finset.prod_eq_zero q (by simp [show y (.inl i) = 0 by simpa using z, Finsupp.mem_support_iff.1 q]))⟩
      replace e : ∀ a, y a = T.ev x (r a) := fun a => by simpa using e (X a)
      rw [map_mul, mul_div_cancel_right₀ _ y2, eval_X, e]
      exact (hC x).trans (mul_le_mul (le_abs_self C) ((pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i =>
        ((congrArg _ (e _)).symm.trans_le (w501625 _ ⟨i, rfl⟩)).trans (le_abs_self B)) (norm_nonneg _) (abs_nonneg C))⟩
  let S := {y | ∃ a ∈ Submonoid.closure (Set.range u), ∃ i < Q.natDegree, y = m.v454453 c * (a * f ^ i)}
  have s1 : ∀ i < Q.natDegree, ∀ q : MvPolynomial (Set.range fun i => (.inr (some i) : m.κ ⊕ Option ι)) ℂ,
      ∀ a ∈ Submonoid.closure (Set.range u), (fun x => eval (fun j => T.ev x (r j.1)) q * T.ev x (m.v454453 c * (a * f ^ i))) ∈
        Submodule.span ℂ ((fun f x => T.ev x f) '' S) := fun i l q => by
    induction q using MvPolynomial.induction_on with
    | C d =>
      intro a t
      simp only [eval_C]; exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_image_of_mem _ ⟨a, t, i, l, rfl⟩))
    | add a b v w => exact fun a t => by simp only [map_add, add_mul]; exact add_mem (v a t) (w a t)
    | mul_X q e v =>
      obtain ⟨_, e, rfl⟩ := e
      intro a t
      convert v _ (mul_mem t (Submonoid.subset_closure ⟨e, rfl⟩)) using 2 with x
      simp [r]; ring
  have s2 : m.v454453 c * f ^ Q.natDegree ∈ Submodule.span w340002 S := w092776 (by
    convert neg_mem (sum_mem fun i t => s1 i (Finset.mem_range.1 t) (Q.coeff i) 1 (one_mem _)) using 2 with x
    by_cases z : T.ev x (m.v454453 c) = 0
    · simp [z]
    have := w105579 _ (pt x) (w779527 x ▸ z)
    rw [map_mul, mul_div_cancel_right₀ _ (w779527 x ▸ z), eval_X, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w087246.coeff_natDegree,
      map_one, one_mul, add_eq_zero_iff_eq_neg'] at this
    rw [map_mul, map_pow, show T.ev x f ^ _ = _ from this]
    simp [Finset.mul_sum, mul_left_comm, r])
  have w624511 : ∀ y ∈ Submodule.span w340002 S, ∃ y', y = m.v454453 c * y' ∧ w274932 fun _ V => ∀ x, (∀ i, T.ev x (u i) ∈ V) → 1 < V.valuation (T.ev x f) →
      V.valuation (T.ev x y') < V.valuation (T.ev x f) ^ Q.natDegree := fun y t => by
    induction t using Submodule.span_induction with
    | mem y t =>
      obtain ⟨a, t, i, l, rfl⟩ := t
      refine ⟨_, rfl, w594107 fun _ V x v w => ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((Submonoid.closure_le (S := V.toSubring.toSubmonoid.comap (T.ev x))).2
        (Set.range_subset_iff.2 v) t))).trans_lt (pow_lt_pow_right₀ w l)
    | zero => exact ⟨0, by simp, w594107 fun _ V x _ w => by simpa using pow_pos (zero_lt_one.trans w) _⟩
    | add _ _ _ _ v w =>
      obtain ⟨a, rfl, v⟩ := v
      obtain ⟨b, rfl, w⟩ := w
      exact ⟨a + b, by ring, w770691 (w283471 v w) fun _ V _ _ k x s t => by
        rw [map_add]; exact Valuation.map_add_lt _ (k.1 x s t) (k.2 x s t)⟩
    | smul d _ _ v =>
      obtain ⟨a, rfl, v⟩ := v
      exact ⟨d • a, (mul_smul_comm _ _ _).symm, w770691 (w283471 v (w152416 (mem_algebraicClosure_iff.1 d.2))) fun _ V _ _ k x s t => by
        rw [map_smul, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 k.2)).trans_lt (k.1 x s t)⟩
  obtain ⟨y, e, w886459⟩ := w624511 _ s2
  obtain rfl := mul_left_cancel₀ (fun z => n (by simp [z])) e
  refine w770691 w886459 fun _ V _ _ h x => ?_
  obtain ⟨i, -, w382937⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (T.ev x (u i))) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  by_cases z : T.ev x (u i) = 0
  · have : (fun i => T.ev x (u i)) = 0 := funext fun a => by simpa [z] using w382937 a (Finset.mem_univ a)
    simp [show T.ev x f = 0 by simpa [this] using hC x]
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (u i))⁻¹ w271445
  have t0 : t ≠ 0 := fun e => inv_ne_zero z (by rw [← ht, e, zero_pow w271445.ne'])
  have sc : ∀ a, T.v593690 j a → (V.valuation (T.ev (Units.mk0 t t0 • x) a) ≤ 1 ↔ V.valuation (T.ev x a) ≤ V.valuation (T.ev x (u i))) :=
    fun a d => by
      rw [show T.ev _ a = _ from d _ x, Units.val_mk0, ht, map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [zero_lt_iff] using z)]
  exact (sc f f1).1 (not_lt.1 fun w => (h _ (fun a => (V.valuation_le_one_iff _).1 ((sc _ (u1 a)).2 (w382937 a (Finset.mem_univ a)))) w).ne
    (by rw [map_pow, map_pow]))

end w581521.w701186
