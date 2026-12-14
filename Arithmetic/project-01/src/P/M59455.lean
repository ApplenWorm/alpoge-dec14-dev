import P.M49607
import P.M98642
import P.M27885

namespace w595962

open w242173.K w123946 w892023 Matrix w357067 w357067.w664428

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem w515976 (w976298 : w421579 Ω) (hW : w421579 W) {φ : ι → w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)}
    (linear : ∀ i, w270328 Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      w106627 Ω W T.toLinearMap ∧ ∀ a, T (v382633 a) = v382633 (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := w001332 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (w139339 w976298) (w139339 hW)
  obtain ⟨M, hM⟩ := (s.v957874 t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.v957874 t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => w983094.induction_on (p := fun x => w443008 W (T x) = M *ᵥ w443008 Ω x) x
    (isClosed_eq (by unfold w443008 w040329; fun_prop) (by unfold w443008 w040329; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem w544855.w541476 (X : w544855 g k Γ) (hW : w421579 W) {φ : ι → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)}
    (linear : ∀ i, w270328 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, w419095 (φ i a) (φ i b) = w419095 a b)
    (w069986 : ∀ x : ι → w811617 (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ w829584 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ w829584 _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : w544855 h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (w069986 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := w480444 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.v576004 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem w983939 (hr : 2 ≤ r) : w163548 r := fun K _ e g k X p _ ι nd w420516 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := w231920 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ w634662 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := w661076 fun _ : Fin 8 => X.w499241
  obtain ⟨W, w, lin⟩ : ∃ W, w421579 W ∧ w270328 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w716444 z.sp
    obtain ⟨-, s, w₂⟩ := w442675 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (v382633 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (w139339 w) (w139339 block)
  have back : w270328 _ W T.symm.toLinearMap := (s'.v957874 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.v957874 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (w314679 i ∘ₗ T.toLinearMap) ∘ₗ w039537 q.symm
  let ψ (i : Fin 8) := w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (w039537 q (T.symm a)) = w314679 i a :=
    congrArg (w314679 i) ((congrArg T (w536091 q.symm _)).trans (T.apply_symm_apply a))
  have w238639 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ w829584 _ := by
    simpa only [w536091] using w343051 q (z.low (w039537 q.symm a) o)
  have isometry (a b) : ∑ i, w419095 (φ i a) (φ i b) = w419095 a b :=
    ((w203326 _ _).symm.trans (z.sp _ _)).trans (w037596 q.symm a b)
  have reindex : w270328 (W.submatrix q q) W (w039537 q.symm) := by simpa using w889145 q.symm (W.submatrix q q)
  have down (i) : w270328 _ _ (φ i) := w387953 reindex (w387953 lin (w931678 i))
  have up (i) : w270328 _ _ (ψ i) := w387953 (w387953 (w977026 (W := fun _ : Fin 8 => X.Ω) i) back) (w889145 q W)
  obtain ⟨Y, hY, fix⟩ := X.w541476 (w412487 q w) down isometry (fun x => ⟨_, fun i => pi i (v569708 x)⟩) low z.ne
    fun a o i => z.up _ (w343051 q.symm o) i
  obtain ⟨κ, bal⟩ := w692113 hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (w420516 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, w807948, hN⟩ := w515976 X.w499241 (w412487 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', w282711, hQ'⟩ := w515976 X.w499241 (w412487 q w) up d
  obtain ⟨Q, w600159, hQ⟩ := w515976 (w412487 q w) X.w499241 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [w238639, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨w412487 q w, ⟨w807948, w282711, w600159⟩,
    fun x => w983094.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ w663529.w495393.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (w343051 q.symm
      (w361434 m)), w135044 m ▸ hQ _⟩, one_ne_zero,
    w983094.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (w983094.prodMap w983094).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => w983094.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, w238639, Pi.single_apply, d₁]
  · simp only [hN, w134848, ← isometry, part]
    simp [Pi.single_apply, w475927, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', w134848, ← isometry, part]
    simp [w475927, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731]
    rw [← natCast_zsmul]
    simp

end w595962
