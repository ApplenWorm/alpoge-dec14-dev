import P.M15994

open w217432 v790910 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module
noncomputable section
namespace w439130.w611278.Dual
namespace w159686

variable {n : Type} [Fintype n] [DecidableEq n]

theorem w729916 {L : AddSubgroup (w811617 n)} (h : L ≤ w123946.w829584 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w123946.w829584 n, m • a ∈ L) : ∃ T l, w430761 L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ w123946.w829584 (w634662 n) ↔ ∀ i : Fin 4, w015127 L (w314679 (i.castAdd 4) (T a)) ∧
        w314679 (i.natAdd 4) (T a) - ∑ j, A i j • w314679 (j.castAdd 4) (T a) ∈ L := by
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
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - w494798 A _ i = y (_ - w494798 A _ i)
  rw [map_sub, w996530, w996530, map_sum]
  simp only [map_zsmul]
  rfl

end w159686

theorem w755624 : w159686 := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := w159686.w729916 h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ w634662 (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, w421579 W ∧ w270328 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w716444 z.sp
    obtain ⟨-, s, w₂⟩ := w442675 (w661076 fun _ : Fin 8 => X.w457948.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (v382633 a) :)⟩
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
  have la : ∀ b, b ∈ w123946.w829584 _ ↔ w039537 q.symm b ∈ w123946.w829584 _ := fun b =>
    ⟨w343051 q.symm, fun o => by simpa only [w536091] using w343051 q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, w412487 q w, iso, fun x => ⟨_, fun i => pi i (v569708 x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ w259928 (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ w039537 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w592463]
    rfl
  · have := w343051 q (k N U d u (w039537 q.symm a) (by rw [← map_nsmul]; exact w343051 q.symm o))
    rwa [map_sub, w536091] at this

end w439130.w611278.Dual
