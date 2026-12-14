import P.M39760

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w345778
open Matrix w260135 Topology
open w810138 (v460876 w300491 w613553)

theorem w731930 {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem w109547 {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : w063846} {g : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ} {c₁ c₂ c₃ : w773707 y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : v460876 g K}
theorem w313357 : w109292 c₁ c₁ (1 : v460876 g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem w206999 (h : w109292 c₁ c₂ φ) (k : w109292 c₂ c₃ ψ) : w109292 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => w731930 (h.1 x m) (k.1 x m), fun b m => w731930 (h.2 b m) (k.2 b m)⟩
theorem w842948 {χ : (v460876 g K)ˣ} (h : w109292 c₁ c₂ χ.1) : w109292 c₂ c₁ χ⁻¹.1 := ⟨fun x m => w109547 (h.1 x m), fun b m => w109547 (h.2 b m)⟩
theorem w378987 {φ : v460876 g ℚ} (h : w109292 c₁ c₂ φ) : w109292 c₁ c₂ (w342685 K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (w342685 K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (w342685 K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem w524056 (h : w109292 c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : w109292 c₁ c₂ (φ.map f) :=
  ⟨fun x m => (w565251 f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (w222755 f _ φ)),
    fun x m => (w565251 f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (w222755 f _ φ))⟩
theorem w501958 (h : w109292 c₁ c₂ φ) {x} (m : x ∈ w650785 U K) : φ * w541791 c₁.ρ' K x = w541791 c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [w356792, w356792]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem w314679 {T φ : v460876 g ℚ} (h : v162158 c₁ c₂ T φ) (k : w109292 c₂ c₁ ψ) : (ψ * w342685 K φ).trace = (ψ * w342685 K T).trace := w577332 fun f => by
  have t : ∀ M : v460876 g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, w565251, w565251, h.2 _ (w524056 k f)]
theorem w408523 {x} (m : x ∈ w650785 U K) : w541791 ρ K x ∈ w427540 K (w138673 U ρ i) :=
  (Submodule.span_le (p := (w427540 K (w138673 U ρ i)).toSubmodule.comap (w541791 ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (w356792 ρ K x).symm⟩) m
theorem w139570 {A : Subalgebra ℚ (v460876 g ℚ)} {a} (h : a ∈ w823596 A) : w342685 K a ∈ w823596 (w427540 K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => w542506 m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem w581437 {A : Subalgebra ℚ (v460876 g ℚ)} (h : φ ∈ w823596 (w427540 K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ w823596 A :=
  ⟨w366328.1 ((w758194 A).le h.1) f, fun a m => by rw [← w222755, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), w565251]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : v460876 g ℚ_[l]}
variable (c₁ c₂ n) in
def w369169 : Prop := (∀ b ∈ w413114 U ρ i, n * w342685 _ b = w342685 _ b * n) ∧
  ∀ x ∈ w650785 U ℚ_[l], n * w541791 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = w541791 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem w944199 (c : w773707 y U ρ i) {x} (h : x ∈ w650785 U ℚ_[l]) : (c.V l).1 * w541791 ρ _ ((c.w l)⁻¹.1 *ᵥ x) = w541791 c.ρ' _ x * (c.V l).1 := by
  rw [(c.w944199 l _ (c.w944199 l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem w807418 (h : w109292 c₁ c₂ χ) : w369169 c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => w731930 (w731930 (c₁.vb l b m) (h.2 b m)) (w109547 (c₂.vb l b m)), fun _ m => w731930 (w731930 (w944199 c₁ m) (w501958 h m)) (w109547 (w944199 c₂ m))⟩
theorem up (h : w369169 c₁ c₂ n) : w109292 c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ w650785 U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := w731930 (w731930 (w109547 (w944199 c₁ m')) (h.2 _ m')) (w944199 c₂ m')
  rwa [w356792, w356792] at this, fun b m => w731930 (w731930 (w109547 (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem w369169.w541791 (h : w369169 c₁ c₂ n) {x} (m : x ∈ w650785 U ℚ_[l]) : n * w541791 ρ _ x = w541791 ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.w944199 l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : w265173 y U ρ τ i) (z : w254209 U ρ τ i) (m0 : 0 < m)
include u
theorem w571457 : i ∈ w413114 U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem w648733 (h : w369169 c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ w413139 U ρ i m l, n * a * n' ∈ w413139 U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (w571457 u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.w944199 l _ (c₁.w944199 l x a).1.1).1.2, w980120 (c₂.int l).2.2 (w980120 (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.w541791 a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem v509008 (h : w369169 c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (w413139 U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.w648733 m l m0).ge (d.w658913 fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem v558972 {χ : (v460876 g ℚ_[l])ˣ} (h : w109292 c₁ c₂ χ.1) : w536022 (w413139 U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨v509008 z m0 (w807418 h), v509008 z m0 (w807418 (w842948 h)), e, fun a k => ⟨w648733 u (w807418 h) e a k, w648733 u (w807418 (w842948 h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem w062030 : n ∈ w823596 (Algebra.adjoin ℚ_[l] (w413139 U ρ i m l)) ↔ w369169 c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨v509008 z m0 h, fun a k => w542506 k ?_⟩⟩
  · rw [z.w648733 m l m0] at h
    exact ⟨fun b k => w542506 h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, w542506 m k, map_mul]),
      fun x k => (h.2 _ (w408523 (c₁.w944199 l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (w571457 u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.w541791 a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem v057790 (w744206 : w590087) (w420516 : w494866) (w031609 : w435401) : w380002 := fun D g => ⟨Fintype.card (Fin (Fintype.card (w613553 g)) → Fin (Fintype.card (w613553 g) + 1)) +
    Fintype.card (w613553 g), fun y U ρ τ i m M G l _ w234606 => by
  have u := G.un
  have z := (w744206 D g).choose_spec y U ρ τ i u
  have e := z.w648733 m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := w130032 (Algebra.adjoin ℚ_[l] (w413139 U ρ i m l))
  have L : w449706 (w413139 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.w910061⟩, 0, fun o k =>
    w025625.2 ((Submonoid.closure_le (S := (w635444 l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r w130284 c₁ c₂ T φ ⟨χ, a, b, b'⟩ w882505 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.v500975
    let S : Setoid (w773707 y U ρ i) := ⟨fun c c' => ∃ χ : (v460876 g ℚ_[l])ˣ, w109292 c c' χ.1, fun _ => ⟨1, w313357⟩, fun ⟨_, h⟩ => ⟨_, w842948 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, w206999 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (w342685 ℚ_[l]).toMonoidHom φ, w378987 k⟩] at h₁ h
    obtain ⟨a, w845128, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (v558972 u z G.pos (hχ c₂)) (v558972 u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.w757149 l w234606 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.w757149 l w234606 k₂)) (c₂.int l).1.2⟩
    convert w206999 (w206999 (w842948 h₁) (hχ c₂)) (up ((w062030 (c₁ := c₂) u z G.pos).1 w845128)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have w382937 := (w062030 u z G.pos).2 (w807418 (w206999 (w378987 pr.1) (w842948 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.v757872 (G.w757149 l w234606) w382937 (fun v mv w136914 => by
    have := w314679 pr (w206999 (w842948 a) (up ((w062030 (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem w136914 (c₁.int l).1.2)) b') (w882505.v509008 _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at w382937 n ⊢
    obtain ⟨P⟩ := (w031609 l).1
    have c : Continuous fun x : v460876 g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := w857388 (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := w581437 (e ▸ w382937) f
    have m₁ := e ▸ w139570 (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.w420516 (G.w757149 l w234606) P j m₁ n₀ fun a k a0 => by
      rw [show (w342685 ℚ_[l] (x.map f)).map P.j = w342685 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine w420516 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (w130284 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := w733837 (I.pm j)
    refine ⟨t, (q t _ w382937.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (w613553 g))
    (Fintype.card (Fin (Fintype.card (w613553 g)) → Fin (Fintype.card (w613553 g) + 1))))
  convert w451333 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [w556455, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end w581521.w418758.w345778
