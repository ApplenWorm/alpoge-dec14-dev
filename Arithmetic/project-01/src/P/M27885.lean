import P.M38716

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem w231920 {L : AddSubgroup (w811617 n)} (h : L ≤ w123946.w829584 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w123946.w829584 n, m • a ∈ L) : ∃ T l, w430761 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ w123946.w829584 _, ∑ j, c j • w314679 j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := w790717 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : w811617 (w634662 n) →ₗ[ℚ] Fin 4 → w811617 n := LinearMap.pi fun i => w314679 (σ (.inl i))
  let q : w811617 (w634662 n) →ₗ[ℚ] Fin 4 → w811617 n := LinearMap.pi fun i => w314679 (σ (.inr i))
  have all : ∀ {P : w811617 n → Prop} {a : w811617 (w634662 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (w314679 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have w592866 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨v569708 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, w419095 a b = w949087 (p a) (p b) + w949087 (q a) (q b) := fun a b => by
    rw [w203326, ← σ.sum_comp, Fintype.sum_sum_type, w464977, w464977]
    rfl
  let r := q - w494798 A ∘ₗ p
  let L' : AddSubgroup (w811617 (w634662 n)) :=
    { carrier := {a | (∀ i, p a i ∈ w501971 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ w501971 L := fun a p b q => w165144 (h p) (h q)
  have low : ∀ a, (∀ i, w314679 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (w790733 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • w314679 i a ∈ w123946.w829584 n := fun a x =>
    all (P := fun y => m • y ∈ w123946.w829584 n) (fun i => w336209 k (x.1 i)) fun i => w336209 k (by
      have := add_mem (le (x.2 i)) (w790733 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : w430424 (M := ⊥) 1 m L' := ⟨m0, fun a => (w710608 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := w592866 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => w285992.2 fun i => map_nsmul (w314679 i) m a ▸ up a x i, fun g a a' x y => by
      have := w285992.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (w314679 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : w870640) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ w340002)) }
  obtain ⟨T, t₁, t₂⟩ := st.v469795
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (w314679 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - w494798 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, w996530]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - w494798 A _ i = y (_ - w494798 A _ i)
  rw [map_sub, w996530, w996530, map_sum]
  simp only [map_zsmul]
  rfl

theorem w188078 (h : w269095 A X π) (q : n ≃ w634662 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → w811617 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : w811617 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] w811617 (Fin g)), w265173 X π W φ l ∧ (∀ γ, w409063 A ε γ → w925012 ε π φ γ) ∧ w270328 X.Ω W ψ ∧
      w270328 W X.Ω χ ∧ (∀ a ∈ w123946.w829584 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ w123946.w829584 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := w231920 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, w421579 W ∧ w270328 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w716444 z.sp
    obtain ⟨-, s, w₂⟩ := w442675 (w661076 fun _ : Fin 8 => X.w457948.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (v382633 a) :)⟩
  obtain ⟨P, J, i, s⟩ := w139339 w
  obtain ⟨P', J', i', s'⟩ := w139339 (w661076 fun _ : Fin 8 => X.w457948.sg)
  have li : w270328 _ W T.symm.toLinearMap := (s'.v957874 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.v957874 s').1 lin z a).symm]
    simp
  have rr : ∀ a, w039537 q.symm (w039537 q a) = a := w536091 q.symm
  let φ (i : Fin 8) := (w314679 i ∘ₗ T.toLinearMap) ∘ₗ w039537 q.symm
  have pi : ∀ i a, φ i (w039537 q (T.symm a)) = w314679 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w123946.w829584 _ := fun a o => by
    simpa only [w536091] using w343051 q (z.low (w039537 q.symm a) o)
  have up : ∀ a ∈ w123946.w829584 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (w343051 q.symm k) i
  have l1 : w270328 (W.submatrix q q) W (w039537 q.symm) := by
    simpa using w889145 q.symm (W.submatrix q q)
  have iso : v463352 (W.submatrix q q) X.Ω φ l := ⟨fun i => w387953 l1 (w387953 lin (w931678 i)),
    fun a b => ((w203326 _ _).symm.trans (z.sp _ _)).trans (w037596 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a, (∑ j, d j • φ j) (w039537 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, w706640, Pi.single_apply, d₁]
  have w022064 : ∀ a ∈ w123946.w829584 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (w343051 q.symm o)
  refine ⟨W.submatrix q q, φ, l, w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, w412487 q w, iso, fun x => ⟨_, fun i => pi i (v569708 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    w387953 (w387953 (w977026 (W := fun _ : Fin 8 => X.Ω) i₀) li) (w889145 q W), ?_, w022064, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ w022064 _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ w259928 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ w039537 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w592463]
      rfl
    · have := w343051 q (k N U d u (w039537 q.symm a) (by rw [← map_nsmul]; exact w343051 q.symm o))
      rwa [map_sub, w536091] at this
  · obtain ⟨_, _, _, s₁⟩ := w139339 (w412487 q w)
    obtain ⟨_, _, _, s₂⟩ := w139339 X.w457948.sg
    exact (s₁.v957874 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.v957874 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w706640]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem w206168 (h : w269095 A X π) {W : Matrix n n ℂ} (w : w421579 W) {ψ : w811617 (Fin g) →ₗ[ℚ] w811617 n}
    {χ : w811617 n →ₗ[ℚ] w811617 (Fin g)} (l₁ : w270328 X.Ω W ψ) (l₂ : w270328 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ w123946.w829584 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ w123946.w829584 _) {U} {t : Fin g → _} {u : _ →+ w632472 A e} (hu : w236420 (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, w314287, q⟩, p⟩ := h.w464246
  have o : ⊤ ≤ (u 0).v207258 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (v790910.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (w505485.v044035 x).2.2 _ u _ (w505485.w042382 hu) (differentiableAt_pi.2 fun i =>
      (hu.w499379 U' (t' i)).2.differentiableAt ((hu.w499379 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨P', hP'⟩ := w.w867373
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have w136914 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => w983094.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (w502884 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', w242173.K.w443008]
    congr 1
  have z0 : ∀ b, j (v382633 b) = 0 ↔ ψ b ∈ w123946.w829584 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (w350878 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).v207258 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (v790910.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (w505485.v044035 hu).2.2 _ u' _ (w505485.w042382 x) (differentiableAt_pi.2 fun i =>
      (x.w499379 U (t i)).2.differentiableAt ((x.w499379 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, w136914, ha, mulVec_mulVec, mul_nonsing_inv _ w314287.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := w663529.w831424 (w561525.w103710 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (w663529.w495393.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ w314287.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := w084821 one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := w663529.w495393.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := w663529.w831424 (w561525.w103710 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = v382633 (χ b) := P.injective (by rw [hN', ← o, w136914])
    rw [← hN] at o
    exact (z0 _).2 (w663529.w495393.2 ⟨_, (P'.injective o).trans r⟩)

end w357067.w664428

end
