import P.M70888
import P.M84457

open w403962 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w730781 w403962.w732699
namespace w595962

open Matrix Complex Filter Topology

def w226188 : Prop :=
  ∀ g ≠ 0, ∃ (K : w158202) (_ : NumberField K) (A : w440208 K) (w : w745039 K),
  w752377 A = g ∧ ¬ w145920 A w

open Cardinal in
private theorem w182383 (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans_eq (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (mk_complex.trans
    (le_antisymm ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_)))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum)

variable {τ : ℂ} (j : ℂ →+* PadicAlgCl 3)

private theorem w948622 (r : ℚ) : ‖j (w244397 r)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * r.den) (by positivity)).1 ?_
  rw [← norm_pow, ← map_pow, ← zpow_natCast, ← w262027, w205253 (t := 0) r.num,
    w922061, map_one, norm_one]
  rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]
  push_cast
  ring

noncomputable def w832318 (τ : ℂ) (r : ℕ) (m n : ℤ) : ℂ :=
  w498431 (diagonal fun _ : Unit => τ) (fun _ => m / (2 * r), fun _ => n / (2 * r))

theorem w232125 (h : 0 < τ.im) (ne : ∀ s t, w755921 s t ≠ w755921 1 1 →
    w868790 s t τ ≠ 0) (x : w340506 Unit) :
    4 * w498431 (diagonal fun _ => τ) ((1 / 2 : ℝ) • x) ^ 4 = ∑ b ∈ [(0, 0), (0, 1),
      (1, 0)].toFinset, w868790 b.1 b.2 τ ^ 3 *
      (v779970 2 (diagonal fun _ => τ) x (w755921 b.1 b.2) + v779970 2 (diagonal fun _ =>
        τ) (-x) (w755921 b.1 b.2)) := by
  have h₁ := w891082 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := w307274 h
  obtain ⟨c, hc, hc'⟩ := w243024 h₁
  have sum : ∀ f : v892385 Unit 2 → ℂ, ∑ b,
    f b = f (w755921 0 0) + f (w755921 0 1) + (f (w755921 1 0) + f (w755921 1 1)) := fun f => by
    rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have p : w244397 1 = -1 := by simpa using w667545 1
  have m : w244397 (-1) = -1 := by simpa using w667545 (-1)
  have k : ∀ s t, w755921 s t ≠ w755921 1 1 → c (w755921 s t) = 2 * w868790 s t τ ^ 3 := fun s t o => by
    have := hc' (w755921 s t)
    simp only [sum, ← w868790.eq_1, e₁] at this
    refine mul_right_cancel₀ (ne s t o) (this.trans ?_)
    fin_cases s <;> fin_cases t <;> simp [w040172, w755921, w680086, w099752,
      w881019, dotProduct, w922061, p, m] at o ⊢
    exacts [by linear_combination -e₂, by linear_combination e₂, by linear_combination e₂]
  have a := hc x
  have b := hc (-x)
  rw [smul_neg, w109532] at b
  rw [sum, k 0 0 (by decide), k 0 1 (by decide), k 1 0 (by decide)] at a b
  rw [w188338 h₁] at b
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unique] at a b
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map, List.sum_cons, List.sum_nil]
  push_cast at a b
  linear_combination (a + b) / 2

theorem w165999 (h : 0 < τ.im) (n₁ : w868790 1 0 τ ≠ 0) (small : ‖j (w868790 1 0 τ)‖ < ‖j
    (w868790 0 0 τ)‖) (k : ℕ)
    (m n : ℤ) : ‖j (w832318 τ (2 ^ k) m n)‖ ≤ ‖j (w868790 0 0 τ)‖ ∧
      (Odd m → ‖j (w832318 τ (2 ^ k) m n)‖ < ‖j (w868790 0 0 τ)‖) := by
  have h₁ := w891082 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := w307274 h
  have pos := (norm_nonneg _).trans_lt small
  have eq : ‖j (w868790 0 1 τ)‖ = ‖j (w868790 0 0 τ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) pos.le four_ne_zero).1 (by
    rw [← norm_pow, ← norm_pow]
    refine w877358.w731530 ?_
    rw [← map_pow, ← map_pow, ← map_sub, sub_eq_of_eq_add e₂, map_pow, map_pow, norm_pow, norm_pow]
    gcongr)
  induction k generalizing m n with
  | zero =>
    obtain ⟨s, a, rfl⟩ : ∃ (s : Fin 2) (a : ℤ), m = s + 2 * a :=
      ⟨⟨(m % 2).toNat, by omega⟩, m / 2, by simp; omega⟩
    obtain ⟨t, b, rfl⟩ : ∃ (t : Fin 2) (b : ℤ), n = t + 2 * b :=
      ⟨⟨(n % 2).toNat, by omega⟩, n / 2, by simp; omega⟩
    have e : w832318 τ (2 ^ 0) (s + 2 * a) (t + 2 * b) = w244397
      (a * b - (a * (t : ℕ) - b * (s : ℕ)) / 2 : ℚ) * w868790 s t τ := by
      rw [w832318, show (_, _) = w680086 (w755921 s t) + w099752 (fun _ => a,
        fun _ => b) by
        ext <;> simp [w680086, w755921, w099752] <;> ring,
          w510129 h₁, ← w667545, ← w928827, w868790]
      congr 2
      simp [w040172, w680086, w755921, w099752, dotProduct]
      ring
    rw [e, map_mul, norm_mul, w948622, one_mul]
    fin_cases s <;> fin_cases t <;> simp [eq, e₁, small, small.le, pos, pos.le]
  | succ k ih =>
    have two : (2 : ℝ) ^ k ≠ 0 := by positivity
    have value : ∀ (m n : ℤ) s t, ‖j (v779970 2 (diagonal fun _ => τ) (fun _ => m / (2 * 2 ^ k),
      fun _ => n / (2 * 2 ^ k))
        (w755921 s t))‖ = ‖j (w832318 τ (2 ^ k) (m + (s : ℕ) * 2 ^ k) (n + (t : ℕ) * 2 ^ k))‖ :=
          fun m n s t => by
      rw [w944069 h₁, w360844, map_mul, norm_mul, w832318]
      convert one_mul _ using 2
      · refine .trans ?_ (w948622 j (((s : ℕ) * n - (t : ℕ) * m) / (4 * 2 ^ k)))
        congr 3
        simp [w040172, w680086, w755921, dotProduct]
        ring
      · congr 2
        ext <;> simp [w680086, w755921] <;> field_simp
    have e := congrArg (‖j ·‖) (w232125 h (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun _ => (map_ne_zero j).1 (norm_pos_iff.1 pos), fun _ =>
        (map_ne_zero j).1 (norm_pos_iff.1 (eq ▸ pos))⟩,
        fun _ => n₁, fun o => (o rfl).elim⟩) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k)))
    have four : ‖(4 : PadicAlgCl 3)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 4)
      (not_lt.1 (mt (v106995.w013709 (n := 4)).1 (by decide)))
    rw [show (1 / 2 : ℝ) • _ = ((fun _ => m / (2 * (2 ^ (k + 1) : ℕ)), fun _ =>
      n / (2 * (2 ^ (k + 1) : ℕ))) : w340506 Unit) by
      ext <;> simp <;> ring, ← w832318, show -_ = ((fun _ => (-m : ℤ) / (2 * 2 ^ k), fun _ =>
        (-n : ℤ) / (2 * 2 ^ k)) :
        w340506 Unit) by ext <;> simp [neg_div], List.sum_toFinset _ (by decide)] at e
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, map_add, map_mul, map_pow,
      map_ofNat, norm_mul,
      norm_pow, four, one_mul] at e
    have le := fun s t => w877358.w673332 ((value m n s t).trans_le (ih _ _).1)
      ((value (-m) (-n) s t).trans_le (ih _ _).1)
    have lt := fun (o : Odd m) t =>
      w877358.w666758 ((value m n 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
      ((value (-m) (-n) 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
    refine ⟨le_of_pow_le_pow_left₀ four_ne_zero pos.le (e.trans_le (w877358.w673332 ?_
      (w877358.w673332 ?_ ?_))),
      fun o => lt_of_pow_lt_pow_left₀ 4 pos.le (e.trans_lt (w877358.w666758 ?_
        (w877358.w666758 ?_ ?_)))⟩ <;>
      rw [norm_mul, norm_pow, pow_succ _ 3]
    exacts [by gcongr; exact le _ _, by rw [eq]; gcongr; exact le _ _, by gcongr; exact le _ _,
      by gcongr; exact lt o _, by rw [eq]; gcongr; exact lt o _,
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (le _ _) (by positivity) pos]

theorem w799213 : ∃ τ : ℂ, 0 < τ.im ∧ IsAlgebraic ℚ (w868790 1 0 τ / w868790 0 0 τ) ∧
    w868790 1 0 τ / w868790 0 0 τ ≠ 0 ∧ ‖j (w868790 1 0 τ / w868790 0 0 τ)‖ < 1 := by
  obtain ⟨u, ⟨alg, u₀⟩, hu⟩ :=
    (w772144.sdiff_finite (Set.finite_singleton 0)).inter_nhds_nonempty
    (interior_mem_nhds.2 w523708)
  have t₁ := (tendsto_const_nhds (x := u)).div ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x := (3⁻¹ : ℂ))
    (by norm_num)).const_add 1) (by simp)
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((v106995.w013709 (p := 3) (n := 3)).2 dvd_rfl))
  have t₃ := ((t₂.const_mul (j u)).div (t₂.add_const 1) (by simp)).norm
  rw [add_zero, div_one] at t₁
  obtain ⟨m, ⟨τ, h, e⟩, lt⟩ := ((t₁.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    (t₃.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp)))).exists
  have ne : ((3 ^ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  replace e : w868790 1 0 τ / w868790 0 0 τ = u * (3 ^ m : ℕ) / (3 ^ m + 1 : ℕ) := e.trans (by
    push_cast at ne ⊢
    simp only [Pi.div_apply, inv_pow]
    field_simp)
  refine ⟨τ, h, ?_⟩
  rw [e]
  exact ⟨(alg.mul (isAlgebraic_natCast _)).mul (isAlgebraic_natCast _).inv,
    div_ne_zero (mul_ne_zero u₀ (by simp)) ne, by simpa [map_ofNat] using lt⟩

theorem w818014 {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω)
    (key : ∀ M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L),
        z.Ω = Ω) (e : w456366 →+* ℂ) :
    ∃ (K : w158202) (_ : NumberField K) (A : w440208 K) (F : w683817 A e g),
      w041200 F.exp.ker Ω 1 := by
  obtain ⟨Λ, hΛ, k⟩ := w987837 h
  obtain ⟨P, hP⟩ := h.w643088
  have tor : w208862 e Λ (w638621 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.w729444, k.w115587, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, w993689] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      w692273 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => v227629.w673185 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : v422919 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [v422919, w896139, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show v779970 4 _ _ = w456002 4 _ a from funext fun b =>
      w944069 h _ b, h.w332979,
      ← eq_inv_smul_iff₀ (w232323 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := w508357 tor
  obtain rfl : w752377 ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.w298663 tor).trans (by simp)
  obtain ⟨F⟩ := ((w700985 K).2 ⟨A.X, A.grp, A.proper, A.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.w740060 tor (w := F.exp) ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  have mem : ∀ v, LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v ∈ F.exp.ker ↔ v ∈ v610481 Ω :=
    fun v => by
    obtain ⟨a, rfl⟩ := P.surjective v
    have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = P (w099752 (m ∘ .inl,
      m ∘ .inr)) := fun m => by
      rw [hP, fromCols_mulVec, one_mulVec]
      rfl
    rw [← hP] at hΛ
    rw [LinearMap.toMatrix'_mulVec]
    exact (Eq.congr_left ((hT _).trans (congrArg u (T.apply_symm_apply _)))).trans
      ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (w993689.trans
        ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e₁ (Sum.elim l.1 l.2)).trans (congrArg P hl).symm⟩,
          fun ⟨m, hm⟩ => ⟨_, P.injective (hm.symm.trans (e₁ m))⟩⟩)))
  refine ⟨K, ‹_›, _, F, h, _, ?_, fun z => (mem z).1, fun z hz => nsmul_mem ((mem z).2 hz) 1⟩
  rw [LinearMap.det_toMatrix']
  exact T.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem w809027 : w226188 := by
  intro g g₀
  obtain ⟨j⟩ := (w182383 3).map RingEquiv.toRingHom
  obtain ⟨τ, h, alg, u₀, small⟩ := w799213 j
  have key := fun M => w418391 h alg (fun e => by
    have := congrArg (‖j ·‖) (mul_right_cancel₀ u₀ (((pow_succ _ 4).symm.trans e).trans
      (one_mul _).symm))
    simp only [map_pow, norm_pow, map_one, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) small four_ne_zero).ne this) g (M := M)
  obtain ⟨n₁, n₀⟩ := div_ne_zero_iff.1 u₀
  rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.2 ((map_ne_zero j).2 n₀))] at small
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w456366 →+* ℂ := (IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ)
  obtain ⟨K, _, A, F, cover⟩ := w818014 (w891082 h) key e
  obtain ⟨L, _, _, z, hz⟩ := key 8 (by decide) (by decide)
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  choose y hy using fun b => v227629.w673185 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.y b)).algHom z.i.toRatAlgHom)
  rw [hz, show z.i ∘ z.y = e ∘ y from funext fun b => (hy b).symm] at hκ
  let E : w758628 (w877358.w980628 ((j.comp e).comp (algebraMap K _))) :=
    ⟨3, j.comp e, fun _ => Iff.rfl⟩
  refine ⟨K, ‹_›, A, w877358.w980628 ((j.comp e).comp (algebraMap K _)), F.dim_eq,
    fun good => ?_⟩
  obtain ⟨b, t, hb, b₀, le⟩ := ((F.w032898 one_ne_zero cover ⟨κ, w568087, hκ⟩
    (mt (w093269 E 2).1 (show ¬ 3 ∣ 2 by decide))).1 good E).1 0 (1, 0)
  obtain ⟨c, c₀, hc⟩ := w417468 (ν := Fin g) h
  have value : ∀ b : v892385 (Fin g) 8, ‖j κ‖ * ‖E.e (y b)‖ =
      ‖j c‖ * ∏ i, ‖j (w832318 τ (2 ^ 2) ((w881019 b).1 i) ((w881019 b).2 i))‖ :=
        fun b => by
    rw [← norm_mul, ← norm_prod, ← norm_mul, ← map_prod, ← map_mul]
    refine congrArg (‖·‖) ((map_mul j _ _).symm.trans (congrArg j ((congrFun hκ b).symm.trans
      ((hc _).trans ?_))))
    norm_num [w832318, w680086, w881019]
  replace le := mul_le_mul_of_nonneg_left le (norm_nonneg (j κ))
  have ne := mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero j).2 w568087)) (norm_ne_zero_iff.2
    ((map_ne_zero E.e).2 b₀))
  rw [value] at ne
  rw [value, value, mul_le_mul_iff_right₀ (norm_pos_iff.2 ((map_ne_zero j).2 c₀))] at le
  refine le.not_gt (Finset.prod_lt_prod_of_nonempty₀ (fun i hi => (norm_nonneg _).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi)) (fun i _ => ?_) ⟨⟨0, g₀.bot_lt⟩,
      Finset.mem_univ _⟩)
  refine ((w165999 j h n₁ small 2 _ _).2 ⟨t.1 i, by
    rw [hb]; simp [w881019, add_comm]⟩).trans_eq ?_
  simp [w832318, w868790, w755921, w680086, w881019]

end w595962
