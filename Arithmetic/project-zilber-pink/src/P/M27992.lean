import P.M71454

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w820644
open Matrix Finset w314652 w765703
open E (w870640)
open W (w039537)

section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem w867180 {ι κ : Type} {A : Matrix ι κ K} (h : w779333 v r A) (l : r ≤ r') : w779333 v r' A := fun i j => (h i j).trans l
theorem w612345 {ι κ : Type} {A : Matrix ι κ K} (h : w779333 v r A) : w779333 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem w956085 {ι κ : Type} (A : Matrix ι κ ℤ) : w779333 v 1 (w622489 K A) := fun _ _ =>
  v.w173738.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem w492113 (p : 0 ≤ r) : g ∈ w943703 L v r ↔ g ∈ G L K ∧ w488775 v 1 g ∧ w779333 v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change w779333 v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact w612345 (one_mul r ▸ b.2.mul c one_pos.le p)
theorem w530722 (p : 0 ≤ r) (l : r ≤ r') : w943703 L v r ≤ w943703 L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (w492113 p).1 h; (w492113 (p.trans l)).2 ⟨a, b, w867180 c l⟩
theorem w267958 (h : w488775 v r g) (h' : w488775 v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : w488775 v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem w019074 (hg : g ∈ G L K) (h : w488775 v b g) (m : k ∈ w943703 L v r) (w277002 : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ w943703 L v (b * r * b) := by
  have f : ∀ k ∈ w943703 L v r, w779333 v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((w492113 p).1 m).2.2 w277002 p).mul h.1 (mul_nonneg w277002 p) w277002
  have f' : ∀ k ∈ w943703 L v r, w779333 v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (w867180 (f k m) l).add w770000
  exact (w492113 (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem w228978 {D : w063846} {M : ℕ} {δ w : w476069 D.n} (g : w837581 D M δ w) (l : w682678) {k η : w872068 D.n l} (hk : k ∈ g.P l)
    (h : η ∈ w943703 D.L (w972854 l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).w499190
  obtain ⟨w456038, w475049, -⟩ := (w492113 (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (v596482 l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, w225675 l g.pos.2.1]; field_simp
  exact b (e ▸ w019074 (mul_mem w456038 c) (w267958 w475049 d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (v596482 l).le)))
section
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)
theorem v249376 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : w427199 D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [w708367.ext, w622489, Matrix.sum_apply, mul_apply]
theorem w506648 {K : Type} [Field K] {v : Val K} {r : ℝ} {k : w427199 D.n K} (h : w779333 v r k) (p : 0 ≤ r) : w779333 v r (b.ext K k) := fun i j => by
  rw [w708367.ext, Matrix.sum_apply]
  exact v660036 _ p fun a _ => by simpa using ((w956085 _).mul h one_pos.le p).mul (w956085 (b.X a)) (by simpa) one_pos.le i j
theorem w188634 {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ w943703 D.L v r) : (Φ k).1 ∈ w943703 D₁.L v r := by
  obtain ⟨-, a, c⟩ := (w492113 p).1 m
  refine (w492113 p).2 ⟨(Φ k).2, ⟨h k ▸ w506648 b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact w506648 b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : w427199 D₁.n K) = b.ext K 1 from this, w708367.ext, w708367.ext, ← sum_sub_distrib]
    simpa only [w708367.ext, Matrix.mul_sub, Matrix.sub_mul] using w506648 b c p
theorem w007546 (w159169 : w078328) (ex : w745613) (e : ε ∈ w481399 D.L ℂ) {g : w476069 D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * w622489 ℚ b.ι = w622489 ℚ b.ι * g.1 ∧ ∀ l : w682678, (w733344 l g₁).1 = b.ext _ (w733344 l g).1 ∧ (w733344 l g₁)⁻¹.1 = b.ext _ (w733344 l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : w682678) a, (w733344 l (Φ a).1).1 = b.ext _ (w733344 l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (v249376 b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((w159169 D₁).1 _ (Φ _).2).2.2 ⟨_, b.w910061.2.2.1.2.2.2.1 _ w253539, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.w910061.2.2.1.2.2.2.1 _ ((((w159169 D).1 g h.1).2.1.1 h).2.2.2 _ w253539)
    change w343542 _ *ᵥ w343542 _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.w932100, (hΦ _).2.1, L.w932100, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem v498322 {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s}
theorem w048228 (κ : w886229 τ c₁ C C' q₁) {l : w682678} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.w910061.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem w804391 (κ : w886229 τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.w910061.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem w969328 (lim : w719631) (w155892 : w879276) (w361913 : w618805) (ex : w745613) (w159169 : w078328) (w553883 : w749718) : w409836 := by
  intro C₃ c c₁
  obtain ⟨C₀, w155892⟩ := w155892 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, w155892⟩ := w155892 C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace w155892 := w155892 D D' i q s τ q₁ κ
  have w936624 := s.w451517.1.fa.2.2.1
  choose Φ hΦ using fun l : w682678 => (ex _ _ _ _ _ κ.b w936624).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : w427199 D.n ℤ, A.map Int.cast = X ∧ ∀ l : w682678, ∃ k, w488775 (w972854 l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    w779333 (w972854 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - w622489 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨w770000, w770000⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [w622489]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, w456038, w475049, w303567⟩ := a l
    obtain ⟨k', k1', w119288, w771312⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ w267958 w456038 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem w475049 w119288, ?_⟩
    rw [show (k * k').1.1 - w622489 _ (A * B) = k.1.1 * (k'.1.1 - w622489 _ B) + (k.1.1 - w622489 _ A) * w622489 _ B by
      rw [show w622489 ℚ_[l] (A * B) = w622489 _ A * w622489 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact w779333.add (by simpa only [one_mul] using w456038.1.mul w771312 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using w303567.mul (w956085 B) (norm_nonneg _) one_pos.le)
  · rintro R r2 w773159 γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨w045403, w763547⟩ := (((w159169 D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, w731638⟩ := w007546 κ.b w159169 ex w936624 w045403
    obtain ⟨y, hy, γ, hγ, e⟩ := w773159 (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, w456038, w475049, w303567⟩ := a l
      obtain ⟨w617143, w020316, -⟩ := (w492113 (norm_nonneg _)).1 (w763547 l)
      have w209388 : w779333 (w972854 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (w622489 _ A - (w733344 l (w858857 γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := w228978 κ.g l (mul_mem (inv_mem w475049) p₀) (w188634 κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, w617143⟩⁻¹ * k)
        ((w492113 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ w267958 ⟨w020316.2, w020316.1⟩ w456038 one_pos.le one_pos.le, by
          have := w020316.2.mul (w303567.add w209388) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, w617143⟩).1 = w733344 l γ₁ from Units.ext ((hΦ l _).1.trans (w731638 l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem w475049) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (w858857 γ₀).1 = (w858857 γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ w460362 h
  choose ϱ li _ using fun l : w682678 => lim D Γ ρ l (τ.v l) w460362
  have w595371 : ∀ (l : w682678) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (w943703 D.L (w972854 l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := w361913 _ D.L l 0 j
    have := v498322 (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((w492113 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (w804391 κ) 2)
  classical
  have key : ∀ l : w682678, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := w595371 l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        w155892 l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := w595371 l (3 * κ.M.factorization l) (by nlinarith only [w048228 κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        w188634 κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have w314287 : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, w269440⟩ := w553883 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((v049081 (w133489 le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.w910061.2.1 _) (w666935 _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (w269440 _ w314287).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (w269440 _ w314287).2).trans (Nat.le_mul_of_pos_left _ κ.b.w910061.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, w314287.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((w492113 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨w770000, w770000⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, w225675 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact w770000.add (w612345 (w956085 _))

end w581521.w608183.w820644
