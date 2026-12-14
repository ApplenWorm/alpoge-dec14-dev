import P.M39760

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135 Polynomial
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}
  {c c₁ c₂ c₃ : w773707 y U ρ i}

theorem w687345 {Y : Type} {b : ℕ} {S : Y → Prop} (h : w775528 b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem w998303 {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem w534500 {a b : v460876 g ℚ} (p : a ∈ w138673 U ρ i) (q : b ∈ w413114 U ρ i) : a * b = b * a := w542506 p q
theorem w265173.w571457 (h : w265173 y U ρ τ i) : i ∈ w413114 U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : v460876 g K}
theorem w275352 {ρ₁ ρ₂ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} : (∀ x ∈ U, φ * w342685 K (ρ₁ x) = w342685 K (ρ₂ x) * φ) ↔
    ∀ x ∈ w650785 U K, φ * w541791 ρ₁ K x = w541791 ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ w541791 ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ w541791 ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [w356792, w356792]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [w356792, w356792] at this⟩
theorem w408523 {S : Submodule K (v460876 g K)} (h : ∀ x ∈ U, w342685 K (ρ x) ∈ S) : ∀ x ∈ w650785 U K, w541791 ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (w541791 ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (w356792 ρ K x)).mpr (h x m))
theorem w109292.mul (p : w109292 c₂ c₃ ψ) (q : w109292 c₁ c₂ φ) : w109292 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem w109292.v308409 {u : (v460876 g K)ˣ} (p : w109292 c₁ c₂ u.1) : w109292 c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def w507647 : Submodule K (v460876 g K) where
  carrier := {φ | w109292 c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem w109292.w342685 {φ : v460876 g ℚ} (p : w109292 c₁ c₂ φ) : w109292 c₁ c₂ (w342685 K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (w418758.w342685 K), fun x m => SemiconjBy.map (p.2 x m) (w418758.w342685 K)⟩
theorem w109292.v657442 (p : w109292 c₁ c₂ φ) : φ ∈ Submodule.span K (w418758.w342685 K '' (w507647 c₁ c₂ ℚ)) := w366328.2 fun f =>
  ⟨fun x m => (w565251 f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (w222755 f _ φ)),
    fun x m => (w565251 f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (w222755 f _ φ))⟩
theorem w254209.v509008 (z : w254209 U ρ τ i) : φ ∈ w427540 K (w138673 U ρ i) ↔ ∀ b ∈ w413114 U ρ i, φ * w342685 K b = w342685 K b * φ :=
  ⟨fun h b m => w542506 h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, w534500 p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.w658913 fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem w254209.v276023 (z : w254209 U ρ τ i) (h : i ∈ w413114 U ρ i) : φ ∈ w823596 (w427540 K (w138673 U ρ i)) ↔
    (∀ x ∈ w650785 U K, φ * w541791 ρ K x = w541791 ρ K x * φ) ∧ ∀ b ∈ w413114 U ρ i, φ * w342685 K b = w342685 K b * φ :=
  ⟨fun p => ⟨w275352.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.v509008.1 p.1⟩, fun p => ⟨z.v509008.2 p.2, fun _ m => w542506 m (Set.forall_mem_image.2 fun _ q => (w636137
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (w275352.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem w210945 : Equivalence fun c₁ c₂ : w773707 y U ρ i => ∃ φ : (v460876 g ℚ)ˣ, w109292 c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [w109292]⟩, fun ⟨_, p⟩ => ⟨_, p.v308409⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem w109292.v201174 (z : w254209 U ρ τ i) {φ : v460876 g ℚ} (p : w109292 c₁ c₂ φ) : w109292 c₂ c₁ (v201174 φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((w145215 (p.1 x m) (w106288.1 (c₁.re.2.2.2.1 x m).1)
    (w106288.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => w553165 b ▸ w145215 (p.2 _ (z.w010438 b m).2)
      (c₁.en _ (z.w010438 b m).2).2 (c₂.en _ (z.w010438 b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : v460876 g ℚ_[l]}
theorem w773707.w718315 (c : w773707 y U ρ i) {b} (m : b ∈ w413114 U ρ i) : w342685 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * w342685 _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem w773707.w062674 (c : w773707 y U ρ i) {x} (m : x ∈ w650785 U ℚ_[l]) :
    w541791 c.ρ' _ x = (c.V l).1 * w541791 ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.w944199 l _ (c.w944199 l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem w372436 : w109292 c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ w650785 U ℚ_[l], n * w541791 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    w541791 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ w413114 U ρ i, n * w342685 _ b = w342685 _ b * n :=
  and_congr (w275352.trans (forall₂_congr fun x m => by rw [c₁.w062674 m, c₂.w062674 m, w998303]))
    (forall₂_congr fun b m => by rw [c₁.w718315 m, c₂.w718315 m, w998303])
theorem w062030 (z : w254209 U ρ τ i) (h : i ∈ w413114 U ρ i) : w109292 c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ w823596 (w427540 ℚ_[l] (w138673 U ρ i)) :=
  (w372436.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.w944199 l x m).1.1, fun p x m => p _ (c.w944199 l x m).1.2⟩)).trans
      (z.v276023 h).symm
theorem w773707.w965897 (z : w254209 U ρ τ i) (c : w773707 y U ρ i) : w342685 ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ w427540 _ (w138673 U ρ i) ∧
    (c.V l)⁻¹.1 * w342685 ℚ_[l] c.γ.1 ∈ w427540 _ (w138673 U ρ i) :=
  ⟨z.v509008.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.v509008.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.w718315 m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem w773707.w067924 (c : w773707 y U ρ i) {b} (m : b ∈ w413114 U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => w897329 (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine w275352.2 (fun x p => ?_) x p
  rw [c.w718315 m, c.w062674 p, w998303]
  exact w275352.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.w944199 2 x p).1.2)
theorem w109292.v276023 (z : w254209 U ρ τ i) (h : i ∈ w413114 U ρ i) {K : Type} [Field K] [CharZero K] {d j : v460876 g K} (p : w109292 c c d)
    (q : ∀ b ∈ w413114 U ρ i, w418758.w342685 K (c.γ.1 * b * c.γ⁻¹.1) * j = j * w418758.w342685 K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.v657442
  have k := (w062030 (c := c) (n := (c.V 2)⁻¹.1 * w418758.w342685 _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using w109292.w342685 ℚ_[2] m)
  have e : w418758.w342685 _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * w418758.w342685 _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * w418758.w342685 _ c.γ.1)) (k.2 _ (c.w965897 z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change w418758.w342685 K r * j = j * w418758.w342685 K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    w897329 (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end w581521.w418758
