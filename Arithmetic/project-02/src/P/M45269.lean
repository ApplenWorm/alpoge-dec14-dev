module
public import P.M60378
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w278155
open MvPolynomial

theorem w034593 {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (w157548 : v140306 H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := w157548 N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem w578776 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (w175621 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) w175621
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem w967854 {A : Type} [AddCommGroup A] (hB : w267093) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have w062960 : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have w462571 : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, w062960, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have w579418 : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [w062960, hmem]
    exact h2 x ((w579418 _ x).1 hw)
  have w713276 : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [w062960]; exact fun h => ht ((hmem _ _).1 h)
  have w472461 : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [w062960, ← QuotientAddGroup.mk_sub, w579418]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e w713276 w472461
  rw [w462571, ← QuotientAddGroup.mk_sub, w579418] at hj2
  exact ⟨j, fun h => hj1 (by rw [w462571]; exact (hmem _ _).2 h), hj2⟩

variable (S : w192698)

theorem w257732 (O : ValuationSubring S.E) (a : S.G.v294081 S.E) :
    S.Integral O a ↔ ∃ x, a.v753664 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, w538510, o, ho, w573381⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at w573381
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, w573381, div_one]
    exact (O.valuation_le_one_iff _).2 (w538510 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem w425165 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : w038048 O q τ)
    {a : S.E} (ha : a ∈ O) (w573381 : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at w573381
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, w573381, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have w713276 : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ w713276)⟩)

theorem w223840 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : w038048 O q τ)
    {a : S.G.v294081 S.E} (h : S.Integral O a) : S.Integral O (S.v089970 τ a) := by
  obtain ⟨x, hx, w538510, o, ho, w573381⟩ := h
  exact ⟨fun l => τ (x l), S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (w538510 l), o, ho,
    w425165 S hτ (w538510 o) w573381⟩

theorem w717376 {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : w038048 O 1 τ)
    {a : S.G.v294081 S.E} (h : S.Integral O a) : S.v154270 O (S.v089970 τ a) a := by
  obtain ⟨x, hx, w538510, o, ho, w573381⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (w538510 l), o, ho, w425165 S hτ (w538510 o) w573381⟩,
    fun l => by simpa using hτ.2 _ (w538510 l)⟩

theorem w807547 {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (w175621 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.v294081 S.E) (m : ℕ), S.v154270 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.v294081 S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.v154270 O u 0) {u : S.G.v294081 S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (w247376 : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (w578776 O hp w175621 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact w247376

theorem w187250 (F : IntermediateField S.k S.E) {γ : S.G.v294081 S.E}
    (hF : ∀ x b, γ.v753664 x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.v089970 τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (w473788.v294081.w627354 γ).v283658
  have hx := (w473788.v294081.w627354 γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact w473788.v294081.v753664.ext h1 hx

theorem w383250 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.v294081 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.w213036 P ↔ S.v089970 τ p ∈ S.w213036 P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.v294081 S.E} (hb : b ∈ S.w885065 P) :
    S.v089970 τ b ∈ S.w885065 P := by
  rw [S.w594019] at hb ⊢
  intro p hp
  have h1 : S.v089970 τ (S.v089970 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.w963817, mul_inv_cancel, S.v834731, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end w278155

theorem w782642 : w278155 := by
  intro w736504 hCE hSC w886360 hFG hGE w889387 w257914 w647901 w736285 w733795 w460165
  intro S K _ _ _ _ P w535621 hgen Γ₀ w603800 w692779 F₀ hF₀
  classical
  obtain ⟨hclosed, w387331⟩ := hSC S K P hgen
  obtain ⟨S₀, w896652, w774598, w310271, -⟩ := hCE S (S.w885065 P) hclosed
  obtain ⟨F₁, hF₁, w969990, -⟩ := w886360 S K P
  obtain ⟨F₂, T₂, hF₂, w001437⟩ := w733795 S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨w517110, w577065⟩ := w535621
  obtain ⟨g, hg⟩ := w603800
  have hex : ∀ γ : S.G.v294081 S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (w473788.v294081.w627354 γ).v283658
  choose w836701 w730512 using hex
  obtain ⟨p, O, hp, w175621, w382930, w385241⟩ := w647901 S.k S.E (T₂ ∪ T₃ ∪ w517110.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (w836701 γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    w382930 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have w723349 : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    w382930 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ w517110, algebraMap S.k S.E t ∈ O := fun t ht =>
    w382930 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have w120139 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (w836701 γ) ∈ O := fun γ hγ l =>
    w382930 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have w926297 : S.w966096 O := hT₃ O w723349
  obtain ⟨H, H₁, hH, hH₁, w093746⟩ := w889387 S O w926297
  have w520982 : ∀ a : S.G.v294081 S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have w254817 : ∀ γ ∈ (g : Set (S.G.v294081 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((w278155.w257732 S O γ).2
        ⟨_, w473788.v294081.w627354 γ, w836701 γ, (w730512 γ).1, (w730512 γ).2, w120139 γ hγ⟩)
    have w651521 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 w254817
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (w278155.w257732 S O _).1 ((hH _).1 (w651521 hna))
    exact (w278155.w257732 S O a).2 ⟨_, w473788.v294081.w627354 a,
      w577065 S.E O hT₄ n a _ y hn (w473788.v294081.w627354 a) hy ⟨o, ho, hyo, hyr⟩⟩
  have w537724 : ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    w520982 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, w213457, hU₀⟩ := w278155.w034593 w896652 w774598 w310271 hp2 (w736504 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, w176862, w208718⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.v294081 S.E)) ∪ U₀))
    ⟨g ∪ w213457.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := w176862
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have w161143 : FiniteDimensional S.k F := inferInstance
  have w179931 : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have w816915 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have w660804 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have w262473 : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have w344635 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.v294081 S.E)) ∪ U₀),
      S.v089970 τ γ = γ := fun τ hτ γ hγ => w278155.w187250 S F₃ (w208718 γ hγ) (w262473 hτ)
  have w999420 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.v089970 τ γ = γ := fun τ hτ γ hγ =>
    w344635 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have w066978 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.v089970 τ u = u := fun τ hτ u hu =>
    w344635 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.w213036 P ↔ S.v089970 τ q ∈ S.w213036 P :=
    fun τ hτ => w969990 τ (w816915 hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.w885065 P, S.v089970 τ b ∈ S.w885065 P :=
    fun τ hτ b hb => w278155.w383250 S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.w885065 P → S.v089970 τ x - x ∈ S.w885065 P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.v089970 τ x - x = S.v089970 τ (x - u) - (x - u) := by rw [map_sub, w066978 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.v294081 S.E) := w213457.toFinset.filter (· ∉ S.w885065 P)
  let A : Set (S.G.v294081 S.E) :=
    {t ∈ {q ∈ S.w213036 P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.w213036 P}
  have hA : S.w486858 P A := w387331 _ U ⟨fun q hq => hq.1, w692779⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.v089970 τ t ∈ A := by
    rintro τ hτ t ⟨⟨w326185, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 w326185, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, w999420 τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, w066978 τ hτ u (w213457.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have w841855 : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.v089970 τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := w257914 S O w926297
  have w660186 : ∀ τ ∈ F.fixingSubgroup, w038048 O 1 τ → ∀ t ∈ A, S.v089970 τ t - t ∈ S.w885065 P := by
    intro τ hτ w993450 t ht
    have hti := w520982 t ht.1.2
    have hd : S.v089970 τ t - t ∈ H₁ :=
      (w093746 _ ((hH _).2 (w278155.w223840 S w993450 hti)) t ((hH _).2 hti)).2
        (w278155.w717376 S w993450 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.v089970 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, w999420 τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := w278155.w807547 S hp w175621 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := w278155.w967854 w460165 (S.w885065 P) (S.v089970 τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.w885065 P).nsmul_mem hj2 p)
    have hus : u ∉ S.w885065 P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.w594019 P _).1 (neg_mem hdu) _ (w841855 τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨w213457.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, w001928, q, hq, hσ⟩, w794032⟩ := w385241 F w161143
  obtain ⟨Φ₀, w946323, w440043⟩ := w736285 S O w926297 w537724 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := w001437 O w926297 hT₂ p hp w175621 {τ | τ ∈ F.fixingSubgroup ∧ w038048 O 1 τ}
    (fun τ hτ => ⟨w660804 hτ.1, hτ.2⟩) w794032
  refine ⟨F, A, c • Φ₀, w179931, w161143, hA, fun t ht => ht.1.2, ?_, σ, w001928, fun τ hτ =>
    ⟨w999420 τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := w946323 j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.v089970 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, w999420 τ hτ _ hnt, sub_self]
    have w500833 : IsOfFinAddOrder (S.v089970 τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (w440043 _ w500833) ?_
    rintro τ' ⟨w794936, w157247⟩
    let M : AddSubgroup (S.G.v294081 S.E) :=
      (S.w885065 P).comap (S.v089970 τ' - 1 : Module.End ℤ (S.G.v294081 S.E)).toAddMonoidHom
    have w259243 : ∀ z, z ∈ M ↔ S.v089970 τ' z - z ∈ S.w885065 P := fun z => Iff.rfl
    have w967500 : ∀ i : ℕ, ((S.v089970 σ) ^ i) (S.v089970 τ t - t) ∈ M := by
      intro i
      rw [w259243, map_sub]
      have ha := w841855 σ w001928 i _ (hAst τ hτ t ht)
      have hb := w841855 σ w001928 i t ht
      rw [map_sub, show ∀ a b : S.G.v294081 S.E, S.v089970 τ' a - S.v089970 τ' b - (a - b) = (S.v089970 τ' a - a) - (S.v089970 τ' b - b)
        from fun a b => by abel]
      exact sub_mem (w660186 τ' w794936 w157247 _ ha) (w660186 τ' w794936 w157247 _ hb)
    have w573381 : Polynomial.aeval (S.v089970 σ) Φ₀ (S.v089970 τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (w967500 i) _
    exact (w259243 _).1 w573381

end w387988.w430892
