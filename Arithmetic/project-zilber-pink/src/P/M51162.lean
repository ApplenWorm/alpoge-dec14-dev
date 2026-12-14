import P.M36655

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302

theorem w998394 {D : w063846} {r M : ℕ} {τ : w427199 D.n ℚ} (h : τ ∈ w265173 D r M) : D.v463352 D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def v667774 {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure w561525 (D : w063846) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → w295602 D.n K) : Prop where
  rel : v667774 (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (w295602 D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem w561525.v509967 {D : w063846} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → w295602 D.n K} (h : w561525 D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := w070423 (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (w719129.2 (by
  rw [w605519, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem w291503 (tau : w646979) (w283685 : v692238) (D : w063846) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.v699051 D)
    (w080042 : 3 < r) (w624511 : w561525 D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, w766109 (w624511.v509967 d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * w766109 n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → w766109 n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.w499190 (3 * r ^ j), ∃ g ∈ S, g.1 = v734540 (w277309 γ)) ∧ W.w997872 D ⊆ closure (W.w093127 '' {α ∈ w265173 D r 3 | ∃ g ∈ S, g.1 = v734540 α}) := by
  have e2 := (w624511.rel 0 1 (by decide)).1
  have f2 := (w624511.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (w343292 (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [w605519 (Z 1 0) (Z 0 1), mulVec_neg, ← w605519] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [w605519, neg_inj] at e2
  obtain ⟨t, hA⟩ := (w725644 ℚ_[r] D.n _ _ _ (w624511.v509967 (by decide)) (w624511.v509967 (by decide)) hh).2 (by rw [← w343292, e2, w758509]) (by rw [← w343292, f2, w846479, w758509])
  have w539138 : Z 0 1 ∈ w654877 (ad D.L _ h) 2 := w719129.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, w954675 D.L s.1 ∧ ∀ k, ∀ w ∈ w654877 (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := w026410 t u0
    have key : ∀ g : w427199 D.n ℚ_[r], (∀ k, ∀ w ∈ w654877 (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        w954675 D.L g ∧ ∀ k, ∀ w ∈ w654877 (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(w582071 t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, w766109, w959722, w758509, neg_one_smul, one_smul, w846479] using hA u k w u0 (w719129.1 m)⟩
  have w857491 : ∀ {s : w427199 D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ w654877 (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], w959722 D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨w070423 m0 w, fun c => by
    have n := w575481 (w070423 m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ w702372)
    refine ⟨w766109 n 1, h2 s s0 _ n ((w697604 n).2 ▸ (((w697604 n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ w575353 v385814 (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (w144029 ?_ (w575481 n 1) (w575481 n _)).symm)), congrArg (w959722 D) (one_smul _ _)⟩
    rw [one_smul, ← w857491 (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact w011938 s1 i _⟩
  obtain ⟨ε, e0, w811134⟩ := w955998 D r _ _ hN (w305212 t w539138 w624511.all)
  have w962180 : ∀ g, Lie.v298013 D.L g → w625294 ε g 1 → ∃ u ∈ S, u.1 = g := fun g w412269 d => ⟨w412269.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (w811134 g w412269 d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.w499190 (3 * r ^ j), ∃ g ∈ S, g.1 = v734540 (w277309 γ) := (v952861 (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((w229411 D _).1 γ).1 m
    rw [show v734540 (w277309 γ) = w656176 ℚ_[r] γ from w541783.w877267 γ]
    refine w962180 _ ⟨IsUnit.of_mul_eq_one _ (w619373 γ).1, w787498 b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (w656176 ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r w702372
  obtain ⟨a, c1, w915672⟩ := v675756 (K := ℚ_[r]) D.mem h
  obtain ⟨τ, w966285, i, v, v', i0, fx, w691979, w621066, w269440, w118471, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 w080042.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(w915672 b m).1.elim fun k e => by simpa using s2 0 b (w450790 t k e), (w915672 b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := w962180 v w691979 fun p q => (w269440 p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, w733006, -⟩ := w244725 ((w015743 one_pos).2 fun p q => (w118471 p q).trans_le (min_le_right _ _))
  obtain ⟨v', w998745, rfl⟩ := w962180 v' w621066 fun p q => (w118471 p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = v734540 τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (w283685 D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (w998394 w966285) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, w314287, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : w427199 D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : w427199 D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (w857491 (s2 2 _ w539138) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (w110838 (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ w314287).trans (pow_le_one₀ (norm_nonneg _) w733006)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ w575353 v385814 two_pos) (mul_pos i0 w314287).ne'
    have z0 : (of fun p _ => Z 0 1 p : w427199 D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := w624511.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (v482476 r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (v083616 ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, w966285, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) w998745)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, w573008 hr.1.pos (w912113 (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end w581521.w926680.M
