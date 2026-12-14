import P.M94749
import P.M94548
import P.M52677
import P.M93233
import P.M51582
import P.M66251
import P.M74480
import P.M22267

section

open w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w317894 {p : ℕ} [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p)
    {e : w687479 →+* ℂ} (L : w158202)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : w115993 L),
      (∀ z, σ (e z) = e (s.1 z)) → w762857 ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    w618520 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := w240928
  refine ⟨y, hy, w877358.w995603 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := w205222 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem w544855.w616295 (X : w544855 g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : w882018 (Fin g)}
      (ha : m • a ∈ w429632 _)
    (hb : m • b ∈ w429632 _) :
      σ.1 (w498431 X.Ω (w940000 a) / w498431 X.Ω (w940000 b)) = w498431 X.Ω
      (w940000 a) / w498431 X.Ω (w940000 b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : w888744 X.lattice 2 0 := fun _ _ => ⟨0, by simp [w126535]⟩
  obtain ⟨d, d₀, hd⟩ :=
    w376132 (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : w882018 (Fin g)} (ha : m • a ∈ w429632 _) :
    σ.1 (w498431 X.Ω (w940000 a)) = d * w498431 X.Ω (w940000 a) := by
    obtain ⟨c, rfl⟩ := w860462 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := w996436 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [v412643, w360844, w040172, w487470, w922061, w882731,
      -nsmul_eq_mul] using w134051 (a' := c)
      ((w168773 _ _ _).smul_mem d (w276911 even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          w246012 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem w950810 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := w137061 (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem w692113 (hr : 2 ≤ r) : w850717 r := fun K _ e g k X p _ ι nd w420516 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (w416337 X.w499241 X.w499241.w515119) fun z =>
    w554083 X.w499241 one_ne_zero 0 (funext fun a => by
      simp [v412643, w360844, z]))
  obtain ⟨m, m₀, hm⟩ := w044336 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : w158202) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ w429632 _ →
      ∃ y, e y = w498431 X.Ω (w940000 a) / w498431 X.Ω (w940000 a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w687479)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : w158202) := ⟨⟩
    refine ⟨_, this, fun a j ha => w317894 ι _ fun σ s h f =>
      X.w616295 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => w950810 A₀ (fix _ fun z hz => ?_) (w420516 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (w996436 ha (dvd_mul_left _ _)) (w996436 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = w498431 X.Ω (w940000 a) / w498431 X.Ω
    (w940000 a₀) by
    obtain ⟨N, N₀, hN⟩ := w044336 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : w498431 X.Ω (w940000 a) = w498431 X.Ω (w940000 a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := w418408.w587706 e
  have w178655 : w282979 r (fun t => ι (E t)) fun a => ι (θ a) :=
    w282979.v074346 e.injective ι c₀ (by
      simpa only [hE, ← value] using w280147 X.w499241 r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    w178655.w867175 hr (w024437 nd)
    (w438219 X.w499241 hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (w076701 ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (w498431 X.Ω (w940000 a₁))⁻¹ * w498431 X.Ω (w940000 a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(w498431 X.Ω (w940000 a₁))⁻¹, ⟨(r : w687479)⁻¹, w584839.2 (by
    simp [w024437 nd]), by simp⟩,
    fun t => ⟨E t, w584839.2 (w371296 w178655 t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, w584839.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := w559830 r₀ hb
  have := congrArg norm (w178655.w443008 (a + w560311 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, w371296 w178655, one_mul, eq] at this
  have one : ‖ι (θ (a + w560311 c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + w560311 c) / θ a₁)⁻¹, w584839.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end w595962

end

section

open w403962.w864268 w403962.w732699
namespace w595962

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem w515976 (w976298 : w021954 Ω) (hW : w021954 W) {φ : ι →
    w882018 (Fin g) →ₗ[ℚ] w882018 (Fin h)}
    (linear : ∀ i, w876888 Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : w340506 (Fin g) →L[ℝ] w340506 (Fin h),
      w106627 Ω W T.toLinearMap ∧ ∀ a, T (w940000 a) = w940000 (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := w322212 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (w176797 w976298) (w176797 hW)
  obtain ⟨M, hM⟩ := (s.w031349 t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.w031349 t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => w985038.induction_on (p := fun x =>
    w635763 W (T x) = M *ᵥ w635763 Ω x) x
    (isClosed_eq (by unfold w635763 w903786; fun_prop) (by
      unfold w635763 w903786; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem w544855.w541476 (X : w544855 g k Γ) (hW : w021954 W) {φ : ι →
    w882018 (Fin h) →ₗ[ℚ] w882018 (Fin g)}
    (linear : ∀ i, w876888 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      w126535 (φ i a) (φ i b) = w126535 a b)
    (w069986 : ∀ x : ι → w882018 (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ w429632 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ w429632 _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : w544855 h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (w069986 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    w552837.w576684 X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.v576004 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem w983939 (hr : 2 ≤ r) : w163548 r := fun K _ e g k X p _ ι nd w420516 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    w552837.w846040 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ w552837.w550196 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := w473067 fun _ : Fin 8 => X.w499241
  obtain ⟨W, w, lin⟩ : ∃ W, w021954 W ∧ w876888 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w209164 z.sp
    obtain ⟨-, s, w₂⟩ := w243466 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (w940000 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (w176797 w) (w176797 block)
  have back : w876888 _ W T.symm.toLinearMap := (s'.w031349 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.w031349 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (w129427 i ∘ₗ T.toLinearMap) ∘ₗ w517304 q.symm
  let ψ (i : Fin 8) :=
    w517304 q ∘ₗ T.symm.toLinearMap ∘ₗ w429469 (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (w517304 q (T.symm a)) = w129427 i a :=
    congrArg (w129427 i) ((congrArg T (w263232 q.symm _)).trans
      (T.apply_symm_apply a))
  have w238639 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ w429632 _ := by
    simpa only [w263232] using w169599 q
      (z.low (w517304 q.symm a) o)
  have isometry (a b) : ∑ i, w126535 (φ i a) (φ i b) = w126535 a b :=
    ((w505582 _ _).symm.trans (z.sp _ _)).trans
      (w720063 q.symm a b)
  have reindex : w876888 (W.submatrix q q) W (w517304 q.symm) := by
    simpa using w552837.w190194 q.symm (W.submatrix q q)
  have down (i) : w876888 _ _ (φ i) :=
    w796658 reindex (w796658 lin (w587105 i))
  have up (i) : w876888 _ _ (ψ i) :=
    w796658 (w796658 (w184037 (W := fun _ : Fin 8 =>
    X.Ω) i) back) (w552837.w190194 q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.w541476 (w788596 q w) down isometry (fun x =>
    ⟨_, fun i => pi i (w486571 x)⟩) low z.ne
    fun a o i => z.up _ (w169599 q.symm o) i
  obtain ⟨κ, bal⟩ :=
    w692113 hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (w420516 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, w807948, hN⟩ :=
    w515976 X.w499241 (w788596 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', w282711, hQ'⟩ := w515976 X.w499241 (w788596 q w) up d
  obtain ⟨Q, w600159, hQ⟩ := w515976 (w788596 q w) X.w499241 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [w238639, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨w788596 q w,
    ⟨w807948, w282711, w600159⟩,
    fun x => w985038.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ w145018.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (w169599 q.symm
      (w361434 m)), w135044 m ▸ hQ _⟩, one_ne_zero,
    w985038.induction_on₂ (p := fun x y =>
      w040172 (N x) (N y) = (1 : ℕ) * w040172 x y)
      (isClosed_eq (by unfold w040172; fun_prop) (by
        unfold w040172; fun_prop)) fun a b => ?_,
    fun x y => (w985038.prodMap w985038).induction_on
      (p := fun x : _ × _ => w040172 (Q' x.1) x.2 =
      (1 : ℕ) * w040172 x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold w040172; fun_prop) (by unfold w040172; fun_prop)) fun a => ?_,
    fun x => w985038.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, w238639, Pi.single_apply, d₁]
  · simp only [hN, w333700, ← isometry, part]
    simp [Pi.single_apply, w435406, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', w333700, ← isometry, part]
    simp [w435406, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731]
    rw [← natCast_zsmul]
    simp

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : w340506 (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ} {a a' : w882018 (Fin g)}

private theorem w343118 (hq : Even q) (h' : w463289 X.Ω X.lattice q F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : w492574 (X.action σ) n a a') :
    σ.1 (F (w940000 a)) = F' (w940000 a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.w292467 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.v305604 (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.w334296 hl (h.v891801 n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.w134051 h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (w940000 a'),
    w360844, w519803, w397331, w545593,
    ← w436927, hz, w205253 (t := 0) (q * z) (by push_cast; ring), w922061, one_mul]

private theorem w285176 (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (w940000 a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • w647555 (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [w246012 (by positivity)]; exact X.exponent _ (w361434 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [w940000, w647555] using key _

end

variable {K : w158202} [NumberField K] {e : w687479 →+* ℂ}
    {X : w544855 g k (w523151 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : w687479 →+* PadicAlgCl p}

private theorem w719150 (s₀ : s ≠ 0) (hs : Even s) (cont : X.v218822 e) {κ : ℂ}
    (w568087 : κ ≠ 0)
    (hκ : ∀ a, κ * w498431 X.Ω (w940000 a) ∈ (v942309 ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → w340506 (Fin g) → ℂ),
      (∀ i, w463289 X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, w276763 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (w940000 a) ∈ (v942309 ι).toSubring.map e) ∧
      w168773 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, w144029⟩ := X.w917216 s₀ hs
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  let G (b : {b : v892385 (Fin g) (s * k) // w888744 X.lattice s (w560311 b)}) :
    w168773 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.w276911 hs b.2⟩
  have span : w168773 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.w454350 s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : w888744 X.lattice s (w560311 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ w568087).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ v942309 ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← w262027, w205253 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), w922061]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (w940000 a) ∈ (v942309 ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (w126535 (w560311 b.1) (s • a)),
      rfl⟩) (hκ (s • a + w560311 b.1)) using 1
    rw [hε, mul_left_comm, w519803, ← Complex.ofReal_ratCast, ← w397331,
      w882731]
    simp [G, v412643, w360844]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (w940000 a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero w568087 (w554083 X.w499241 s₀ _) (X.w803867 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set w687479)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    w589780 (e.comp (algebraMap L w687479)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := w578874 (Γ := w523151 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) w144029 (G b) fun σ h => by
    have w560527 := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.w376132 s₀ hs w560527
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.w731617 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, w568087] using (hd _ b.2).smul κ))
    have v := X.w134051 (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (w560527 _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        w246012 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : w168773 X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (w940000 a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (w940000 a) ∈ (v942309 ι).toSubring.map e := by
    choose z hz using fun a => v227629.w673185 e (h a)
    have : z ∈ Submodule.span w687479 (Set.range y) := by
      refine w976926 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ w940000 Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (v106995.w606391 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ v942309 ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (w584839.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, v106995.w053594,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans v106995.w606391) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).v021012.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.w385762 a'
    obtain ⟨u, u₁, w188269⟩ := X.w351678 (t j) (n := 2 * n) (by positivity) a'
    rw [← X.w134051 (ρ _ (G x.1)).2 (conj _ _) n₀ (w188269 n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ w168773 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [w144029, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem w496358 : w705380 := by
  rintro K _ e g k X w E r s π hr s₀ hs w403806 w420516 cont ⟨κ, w568087, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : w115993 K) : ∃ σ : w523151 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (w723346 e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : w463289 X.Ω X.lattice d F) (c : ∀ σ,
    w276763 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (w940000 a) = e z) (γ : w115993 K)
        (f : w762857 E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ w343118 hd h (c σ) (r₀ j) ha
      (w420516 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      w246012 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := w719150 s₀ hs cont w568087 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := w758815 E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.w292467 σ (r₀ j) a
      exact ⟨⟨a', j, h.v891801 (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          w343118 ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ w168773 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (w940000 t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => w276763 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (w285176 (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ w168773 _ _ _ from (hΦ i).1)).1.v887515 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := w877358.w995603 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ w461946 w ↔ ‖E.e a‖ ≤ 1 :=
    w986125 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show w461946 w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := w461946 w) w403806]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : w687479) * _ = 1 from congrArg (fun x : w461946 w =>
      ((x : K) : w687479)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), w584839.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : w687479) = (π : K) * (b : K) from congrArg
    (fun x : w461946 w => ((x : K) : w687479)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end w595962

end

section

open w403962.w864268 w403962.v724242
namespace w595962

theorem w954889 : w604223 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => w150752 K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    w977094 hr w805327 w150462 w363028
    (w043978 hr.two_le) (w983939 hr.two_le) w496358
    (w692113 hr.two_le) w596424 K A w
  obtain ⟨E⟩ : Nonempty (w758628 w) := (w152893 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, w121221 φ, ⟨φ⟩⟩

end w595962

end
