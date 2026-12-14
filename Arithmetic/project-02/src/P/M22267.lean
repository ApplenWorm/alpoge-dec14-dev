import P.M77699
import P.M14940
import P.M10775

section

open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem w846040 {L : AddSubgroup (w882018 n)}
    (h : L ≤ w429632 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w429632 n, m • a ∈ L) : ∃ T l, w015154 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ w429632 _, ∑ j,
        c j • w129427 j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := w705348 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : w882018 (w550196 n) →ₗ[ℚ] Fin 4 → w882018 n :=
    LinearMap.pi fun i => w129427 (σ (.inl i))
  let q : w882018 (w550196 n) →ₗ[ℚ] Fin 4 → w882018 n :=
    LinearMap.pi fun i => w129427 (σ (.inr i))
  have all : ∀ {P : w882018 n → Prop} {a : w882018 (w550196 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (w129427 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have w592866 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨w486571 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, w126535 a b = w426816 (p a) (p b) + w426816 (q a) (q b) :=
    fun a b => by
    rw [w505582, ← σ.sum_comp, Fintype.sum_sum_type, w954620,
      w954620]
    rfl
  let r := q - w001079 A ∘ₗ p
  let L' : AddSubgroup (w882018 (w550196 n)) :=
    { carrier := {a | (∀ i, p a i ∈ w489908 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ w489908 L :=
    fun a p b q => w512212 (h p) (h q)
  have low : ∀ a, (∀ i, w129427 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (w867620 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • w129427 i a ∈ w429632 n := fun a x =>
    all (P := fun y => m • y ∈ w429632 n) (fun i =>
      w966293 k (x.1 i)) fun i =>
        w966293 k (by
      have := add_mem (le (x.2 i)) (w867620 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : w101292 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (w924950 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := w592866 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => w358420.2 fun i => map_nsmul (w129427 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := w358420.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (w129427 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : w982096) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ w456366)) }
  obtain ⟨T, t₁, t₂⟩ := st.w330043
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (w129427 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - w001079 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, w535168]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - w001079 A _ i = y (_ - w001079 A _ i)
  rw [map_sub, w535168, w535168, map_sum]
  simp only [map_zsmul]
  rfl

theorem w715895 (h : w054684 A X π) (q : n ≃ w550196 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → w882018 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : w882018 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] w882018 (Fin g)), w943462 X π W φ l ∧
      (∀ γ, w075739 A ε γ → w895582 ε π φ γ) ∧ w876888 X.Ω W ψ ∧
      w876888 W X.Ω χ ∧ (∀ a ∈ w429632 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ w429632 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := w846040 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, w021954 W ∧ w876888 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w209164 z.sp
    obtain ⟨-, s, w₂⟩ :=
      w243466 (w473067 fun _ : Fin 8 =>
      X.w457948.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (w940000 a) :)⟩
  obtain ⟨P, J, i, s⟩ := w176797 w
  obtain ⟨P', J', i', s'⟩ :=
    w176797 (w473067 fun _ : Fin 8 => X.w457948.sg)
  have li : w876888 _ W T.symm.toLinearMap := (s'.w031349 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.w031349 s').1 lin z a).symm]
    simp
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
    simpa using w190194 q.symm (W.submatrix q q)
  have iso : w250265 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => w796658 l1 (w796658 lin (w587105 i)),
    fun a b => ((w505582 _ _).symm.trans (z.sp _ _)).trans
      (w720063 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (w517304 q (T.symm (w429469 (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, w024948, Pi.single_apply, d₁]
  have w022064 : ∀ a ∈ w429632 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (w169599 q.symm o)
  refine ⟨W.submatrix q q, φ, l, w517304 q ∘ₗ T.symm.toLinearMap ∘ₗ w429469
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, w788596 q w, iso, fun x =>
      ⟨_, fun i => pi i (w486571 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    w796658 (w796658 (w184037 (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (w190194 q W), ?_, w022064, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ w022064 _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.w690454 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨w517304 q ∘ₗ T.symm.toLinearMap ∘ₗ w291295 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ w517304 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w381024]
      rfl
    · have := w169599 q (k N U d u (w517304 q.symm a) (by
        rw [← map_nsmul]; exact w169599 q.symm o))
      rwa [map_sub, w263232] at this
  · obtain ⟨_, _, _, s₁⟩ := w176797 (w788596 q w)
    obtain ⟨_, _, _, s₂⟩ := w176797 X.w457948.sg
    exact (s₁.w031349 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.w031349 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w024948]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem w376594 (h : w054684 A X π) {W : Matrix n n ℂ}
    (w : w021954 W) {ψ : w882018 (Fin g) →ₗ[ℚ] w882018 n}
    {χ : w882018 n →ₗ[ℚ] w882018 (Fin g)} (l₁ : w876888 X.Ω W ψ)
      (l₂ : w876888 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ w429632 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ w429632 _) {U} {t : Fin g → _} {u : _ →+ w967473 A e}
      (hu : w420814 (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, w314287, q⟩, p⟩ := h.w464246
  have o : ⊤ ≤ (u 0).v036027 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (w997497 A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (w360214 x).2.2 _ u _ (w657616 hu)
      (differentiableAt_pi.2 fun i =>
      (hu.w499379 U' (t' i)).2.differentiableAt ((hu.w499379 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.w643088
  obtain ⟨P', hP'⟩ := w.w643088
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have w136914 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => w985038.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (w099752 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', w635763]
    congr 1
  have z0 : ∀ b, j (w940000 b) = 0 ↔ ψ b ∈ w429632 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (w973172 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).v036027 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (w997497 A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (w360214 hu).2.2 _ u' _ (w657616 x)
      (differentiableAt_pi.2 fun i =>
      (x.w499379 U (t i)).2.differentiableAt ((x.w499379 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, w136914, ha, mulVec_mulVec, mul_nonsing_inv _ w314287.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      w877994 (w545310 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (w145018.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ w314287.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := w270022 one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := w145018.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      w877994 (w545310 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = w940000 (χ b) := P.injective (by rw [hN', ← o, w136914])
    rw [← hN] at o
    exact (z0 _).2 (w145018.2 ⟨_, (P'.injective o).trans r⟩)

end w403962.w864268.w552837

end

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699 w403962.w814108
namespace w595962

open NumberField Module Real

theorem w020505 : Computable w422190 := by
  have hc : Computable w814108.w032286 := by
    unfold w814108.w032286
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (w814108.w571240.comp hc)

theorem w202749.le {g M n B : ℕ} {C : ℕ → ℕ} (h : w202749 g M C) (hB : ∀ k ≤ w422190 n,
    C k ≤ B) {L : w982096}
    [NumberField L] (y : w644027 g M L) (deg : finrank ℚ L ≤ w814108.w032286 n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (w739387 : log |(discr L : ℝ)| ≤ w814108.w352827 (w814108.w032286 n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (w422190 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ w814108.w032286 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, w422190, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (w814108.w032286 n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem w013556 : w656138 := by
  refine ⟨_, w020505, ?_⟩
  rintro _ M d B C hM w376869 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : w456366 →+* ℂ, e.comp (algebraMap K w456366) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w456366 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w456366 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    w552837.w799215 (g := w752377 A) (w552837.w209709 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ :=
    w552837.w715895 (n := Fin (8 * w752377 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    w552837.w376594 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, w739387⟩ :=
    w459748 (n := w752377 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) w739387⟩

theorem w427358 : w490655 := by
  refine ⟨_, w020505, ?_⟩
  rintro _ M d m B C hM w376869 hm h hB K _ A S σ U t u Ω N hK rfl good x w976298 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN hm ker exp
  obtain ⟨L, _, y, e, deg, w739387⟩ :=
    w459748 (n := w752377 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) w376869 good (b.w554820 hm q) (by omega) hm (by
      omega) fun _ => b.w472529 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) w739387⟩

end w595962

end
