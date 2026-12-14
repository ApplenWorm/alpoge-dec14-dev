import P.M77699
import P.M55301
import P.M91982

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module

variable {K M : w982096} [NumberField K] [NumberField M] {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ}

theorem w577414 {A : w667230 K} {X : w366926 M e ε (Fin g)}
    {π : w882018 (Fin g) →+ w316265 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : w552837.w054684 A X π) (q : n ≃ w552837.w550196
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → w882018 n →ₗ[ℚ] _) (l : ℕ) (ψ : w882018 (Fin g) →ₗ[ℚ] _),
      w552837.w943462 X π W φ l ∧
      (∀ γ, w552837.w075739 A ε γ → w552837.w895582 ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ w429632 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := w552837.w905520 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, w021954 W ∧ w876888 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w209164 z.sp
    obtain ⟨-, s, w₂⟩ :=
      w243466 (w473067 fun _ : Fin 8 =>
      X.w457948.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (w940000 a) :)⟩
  have rr : ∀ a, w517304 q.symm (w517304 q a) = a := w263232 q.symm
  let φ (i : Fin 8) := (w129427 i ∘ₗ T.toLinearMap) ∘ₗ w517304 q.symm
  have pi : ∀ i a, φ i (w517304 q (T.symm a)) = w129427 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w429632 _ := fun a o => by
    simpa only [w263232] using w169599 q
      (z.low (w517304 q.symm a) o)
  have up : ∀ a ∈ w429632 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (w169599 q.symm k) i
  have l1 : w876888 (W.submatrix q q) W (w517304 q.symm) := by
    simpa using w552837.w190194 q.symm (W.submatrix q q)
  have iso : w250265 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => w796658 l1 (w796658 lin (w587105 i)),
    fun a b => ((w505582 _ _).symm.trans (z.sp _ _)).trans
      (w720063 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, w517304 q ∘ₗ T.symm.toLinearMap ∘ₗ w429469
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, w788596 q w, iso, fun x => ⟨_, fun i => pi i (w486571 x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.w690454 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨w517304 q ∘ₗ T.symm.toLinearMap ∘ₗ w291295 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ w517304 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w381024]
      rfl
    · have := w169599 q (k N U d u (w517304 q.symm a) (by
        rw [← map_nsmul]; exact w169599 q.symm o))
      rwa [map_sub, w263232] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w024948, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using w169599 q.symm o

theorem w159873 (Y : w366926 K e ε (Fin g)) :
    ∃ X : w544855 g 1 (w523151 (e '' K)),
    X.lattice = w429632 _ ∧ ∀ a : w882018 (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 := by
  choose s hs using fun σ : w523151 (e '' K) =>
    w220579 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : w523151 (e '' K) →* w558530 K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, w765458 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ w429632 _ →
      w492574 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ w429632 _ ∧ ∃ l ∈ w429632 _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.w691979.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : w882018 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (w229436 Y.w457948 0).elim fun _ => left_ne_zero_of_mul
  let F (a : w340506 (Fin g)) := Y.c⁻¹ * w498431 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (w940000 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.w457948.w456816, w329547]
    rfl
  have form : w463289 Y.Ω (w429632 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.w457948.sg.w515119
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, w985513, w731808, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := w145018.1 hl
    have := congrFun (w995127 Y.w457948.sg m) ((2 : ℝ) • a)
    simp only [F, w360844, hm, smul_add, w478646,
      w844390] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, w429632 _, Y.Φ.comp res, Y.w457948.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := w123647 a
    obtain ⟨n, n₀, hn⟩ := w123647 b
    replace hm := w116467 (dvd_mul_right m n) hm
    replace hn := w116467 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨w026888, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := w512212 hl ub
    obtain ⟨y, hy⟩ := w512212 w026888 hl'
    obtain ⟨z, hz⟩ := w512212 hl hl'
    rw [← Y.w457948.ex, hs, (act.2 a (w116467 (dvd_mul_right _ _) hm)).2 b
      (w116467 (dvd_mul_right _ _) hn), Y.w457948.ex]
    generalize m * n = N at hx hy
    refine (w205253 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [w126535, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := w229436 Y.w457948 0
    obtain ⟨a, ha⟩ := w860462 two_ne_zero (w560311 b)
    exact hb (by rw [ha]; simp [w804079,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := w123647 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨w026888, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := w512212 hl w026888
  rw [value, hs,
    (act.2 _ (w116467 (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (w940000 (U a)), w360844,
      w146870, w205253 (t := 0) (4 * x), w922061,
    one_mul]
  replace hx := (w333700 _ _).trans (congrArg _ hx)
  rw [w329547, w844390] at hx
  rw [w329547, w478646]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem w560821 :
    (w523151 (e '' K)).index ≠ 0 ∧ (w523151 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ w523151 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K w456366)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem w388863 : w941755 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, π, k⟩ :=
    w552837.w799215 (g := w752377 A) (w552837.w209709 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := w577414 (n := Fin (8 * w752377 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ :=
    w814108.w512005 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, w244397, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := w693972 w600479
    (w552837.w209709 A) w376869
  obtain ⟨L, _, le₂, w468718, fix⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 (w552837.w209709 A))).comp
      (v243971 le₁)) fin
    ((w600479 _ (w552837.w209709 A) _ w376869).2.le.trans
      (Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((w309365 fin).imp fun S k γ => k (v243971 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.v452872 (le₁.trans le₂) fun γ => lift _ ⟨(fix (v243971 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, w502884, w512847⟩ := w159873 Y
  choose! a ha using k.w069986
  refine ⟨_, Z, w560821.1, w560821.2.trans (w468718.trans (Nat.mul_le_mul_left _ (w273849.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => w512847 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, w502884, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w544855.v576004 (X : w544855 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : w021954 W) {ι : Type} [Fintype ι]
    {φ : ι → w882018 (Fin h) →ₗ[ℚ] w882018 (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      w635763 X.Ω (w940000 (φ i a)) = N *ᵥ w635763 W (w940000 a))
        (isometry : ∀ a b, ∑ i, w126535 (φ i a) (φ i b) = w126535 a b)
    {L : AddSubgroup (w882018 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (w882018 (Fin h) ⧸ L)} (w938192 : ∀ a a' : w882018 (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : w882018 (Fin g)) = (l • φ i a' : w882018 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', w492574 u n a a' → w492574 u n b b' →
      σ.1 (w244397 (w126535 a b : ℚ)) = w244397 (w126535 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', w463289 W L (r ^ 2) F ∧ w463289 W L (r ^ 2) F' ∧
        w276763 σ.1 u F F' := by
  have power (f : ι → ℂ) : w244397 (∑ i, f i) = ∏ i, w244397 (f i) := by
    rw [w244397, Finset.mul_sum, Complex.exp_sum]
    rfl
  have w727026 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : w492574 u ((∏ i, n i) * l) a a')
    (i) :
      w492574 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine w492574.v873494 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [w492574, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, w938192 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using w727026 n n₀ 1 ha i) (by
      simpa using w727026 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (w416337 X.w499241 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (w123647 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.w292467 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := w492574.v873494 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [w492574, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => w322212 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * w040172 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * w040172 x
    y :=
    w985038.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * w040172 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * w040172 x y)
      (isClosed_eq (by unfold w040172; fun_prop) (by
        unfold w040172; fun_prop)) (fun a b => by
        simp only [hT, w333700]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w435406, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : w463289 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      w463289 W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        w360844 (r ^ 2 : ℕ) (w940000 x) G (T i a) := by
    have small := w463289.v414582 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.w499241
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := w639137 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, w435406,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨w547856.v227210 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.w499241) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => w985038.induction_on (p := fun x =>
        w635763 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ w635763 W x) x (isClosed_eq (by
          unfold w635763 w903786; fun_prop) (by
            unfold w635763 w903786; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.w499241.w643088
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' w940000 w146870) _ _)
    rw [w360844, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (w232323 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => w862492 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (w727026 n n₀ _ ha i)

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g : ℕ}

private def v208223 (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] w882018 (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem w357887 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    w635763 Ω (w940000 (v208223 g x)) = w382696 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem w938068 (x y) :
    w126535 (v208223 g x) (v208223 g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [v208223, w126535, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem w839224 {x} : v208223 g x ∈ w429632 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [w429632, v208223, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem w294356 {Ω N : Matrix (Fin g) (Fin g) ℂ} (w976298 : w021954 Ω)
    {p : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)}
    (linear : ∀ a, w635763 Ω (w940000 (p a)) = N *ᵥ w635763 Ω (w940000 a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ w429632 _, d • p l ∈ w429632 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : w882018 (Fin h) →ₗ[ℚ] w882018 (Fin g))
      (ψ : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin h)), w021954 W ∧
        (∀ a, w635763 Ω (w940000 (φ a)) = M *ᵥ w635763 W (w940000 a)) ∧
      (∀ a b, w126535 (φ a) (φ b) = w126535 a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ w429632 _ → a ∈ w429632 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, v208223 g (E *ᵥ x) = p (v208223 g x) :=
    ⟨LinearMap.toMatrix' ((v208223 g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (w839224 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (w839224.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have w732858 : E * E = E := ext_iff_mulVec.2 fun x => (v208223 g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    w147610 (Rat.castHom ℂ)
    (N := N) (e := e) w976298 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, w732858, Nat.cast_smul_eq_nsmul])) (by
      have : w382696 Ω * E.map ((↑) : ℚ → ℂ) = N * w382696 Ω := by
        ext a b
        have := linear (v208223 g (Pi.single b 1))
        rw [← hE, w357887, w357887, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, v208223 g ∘ₗ Φ.mulVecLin ∘ₗ (v208223 h).symm,
    v208223 h ∘ₗ Ψ.mulVecLin ∘ₗ (v208223 g).symm, hW, (v208223 h).surjective.forall.2 fun x => ?_,
    (v208223 h).surjective.forall₂.2 fun x y => ?_, (v208223 g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (v208223 h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((v208223 h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, w357887,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, w938068]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (w839224 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact w839224.2 (int x n hn)

theorem w520211 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (w050415 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using w050415
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem w677468 : w436017 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ w429632 (Fin g)) : (c * k) • p l ∈ w429632 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    w294356 X.w499241 hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : w882018 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := w520211 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.w050415 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.v576004 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (w308471 fun m hm =>
      (w334296 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, w545593, hp.adjoint, keep, w436927]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end w595962

end
