import P.M69038
set_option autoImplicit false

namespace w803620.w013702.v155653
open IntermediateField Set w740347.w196953.J w955610 Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def w583508 (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace w583508
variable {a a' : L} {b b' : S}
theorem mul (p : w583508 φ a b) (q : w583508 φ a' b') : w583508 φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : w583508 φ a b) (q : w583508 φ a' b') : w583508 φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : w583508 φ a b) (n : ℕ) : w583508 φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem v284890 (n : ℕ) : w583508 φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem v122109 : w583508 φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem v227210 {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, w583508 φ (f i) (g i)) : w583508 φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel v122109 fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, w583508 φ (m i j) (m' i j)) : w583508 φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : w583508 φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem v308409 (p : w583508 φ a b) (n : b ≠ 0) : w583508 φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : w583508 φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem w305471 (p : w583508 φ a b) (h : O.valuation (a' - a) < 1) : w583508 φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : w583508 φ (a' - a) 0) p
end w583508

theorem w683382 (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem w001119 (μ : L) (ξ : κ → L) : v778588 (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * w707046 D ξ := by
  have e : v778588 (D ·) (·.elim 1 ξ) = w707046 D ξ := w683382 .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, v778588, v778588, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem v081207 (h : w588642 D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : w588642 D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem w396678 (h : w588642 D O m g γ) {a : L} (l : a ∈ O) : w588642 D O m (a * g) γ := v081207 h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem w395834 (h : w588642 D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, w588642 D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ w396678 h (o c)
theorem w683317 {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, w707046 D' v = J * w707046 D v) : w588642 D' O m g γ ↔ w588642 D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (w840570 : w931621) {y : κ → L} (f : w387038 y D) (d : w927134 Ω O)
include w840570 f d
theorem w443592 {x : Option κ → L} (h : ∀ o, w588642 D O m (x o) γ) : w588642 D O ((Fintype.card κ + 1) * m + 1) (v778588 (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, w382937⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((w382937 _).trans_eq (by rw [z, map_zero])))).symm
  have q : v778588 (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * v778588 (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, w001119, ← mul_one (γ ^ _)]
  refine w396678 (((w840570 Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (w382937 _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] w840570 d in
theorem v208596 : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem v798554 {i : κ} (v : w220459 Ω O y i) (u : w369767 O (y i)) (h : w588642 D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(w840570 Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show w707046 D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem v784864 {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * w707046 D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ v657442 k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ w850611 k (D ·) x * v657442 k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (v778588 (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show v778588 (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, w001119]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem w373349 (c : ∀ c : k, w583508 φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, w583508 φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def w850436 (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, w387038 (k := k) u E → w220459 k O u i → w369767 O (u i) → (∀ j, w583508 φ (u j.1) (w j)) → w387038 (k := k) w Δ →
  ∀ g η A h r, w583508 φ g (A * ∏ j, h j) → w583508 φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * w707046 Δ h) → ∃ m, w583508 φ (u i * m) (A * w707046 Δ h) ∧
    ∀ U, w927134 k U → ∀ a, ∀ β ≠ (0 : L), w588642 E U a g (U.valuation β) → w588642 E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → w588642 E U (a + 1) m (U.valuation β)

theorem w938564 [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (w676138 : w846000) (w102785 : w866873) (w840570 : w931621) (rel : w243048) (log : w938007) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (w254406 : w850436 k φ (.inl i : τ ⊕ κ)) (fg : v021549 k L)
    (w269440 : w220459 k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (w592866 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, w583508 φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, w583508 φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, w583508 φ (y j) (y' j)) (f : w387038 y D) (f' : w387038 y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (w331914 : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ v657442 k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | w161820 D w γ g.1}) :
    ∀ b ∈ w850611 k (Δ ·) x * v657442 k x ^ c, ρ * b ∈ φ '' {g | w161820 D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have w628036 : ∀ U : ValuationSubring L, w927134 Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine v784864 _ ⟨⟨⟨φ '' {g | w161820 D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((w840570 Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => w396678 (q U d) (w628036 U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at w269440
  have w617143 : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, w676561, ⟨π, un⟩, up, -, w398963⟩ := w102785 k L fg _ O z _ w269440
  obtain ⟨D₀, f₀⟩ := (w676138 k L fg _ z w269440.1).1.exists
  obtain ⟨E, w864189⟩ := (w676138 k L fg _ _ (up π un).1).1.exists
  obtain ⟨w847787, w391106⟩ := (w676138 k L fg _ z w269440.1).2 _ E w864189
  obtain ⟨v, w573381⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, w583508 φ (z j.1) (v j) := ⟨_, fun j => ⟨w676561 j.1, rfl⟩⟩
  obtain ⟨w427920, tb⟩ := w398963 S φ v w592866 lo cs w573381
  obtain ⟨Γ, w777816⟩ := (w676138 k S w427920 _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, w553964⟩ := log k L fg _ z D₀ f₀ O _ π E w269440 un w864189
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (w617143 j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have w032096 : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have w280421 : v ∘ n = y' := funext fun a => by
    subst hz
    exact (w573381 (n a)).2.symm.trans (hy a).2
  have w080042 := (rel k _ S _ κ v Γ Δ n w777816 (w280421 ▸ f') (w032096 _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (w573381 ⟨.inl j, q⟩).2⟩)).1
  have w355409 : w583508 φ (v778588 (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * w707046 Δ ξ) := w001119 (D := Δ) _ ξ ▸ w583508.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show w583508 φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (w553964 S φ v Γ lo cs w573381 w777816 (n a) (g o)).imp fun _ q =>
      q.trans ((w080042 a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, w747348, w583709⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), w583508 φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ w707046 Γ b = w707046 Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (w032096 _ fun _ _ => rfl) fun _ => rfl).symm), (w683382 n _ fun a => w032096 _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (w080042 a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact w583508.v227210 (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show w583508 φ (algebraMap Ω L (t j)) _ from w617143 j ▸ w573381 ⟨.inl j, q⟩,
        fun a _ => show w583508 φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ w583508.v122109⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (w777816.dual a _)
  have w459056 : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (w583508.v284890 (φ := φ) e).w305471 ε
  have t0 := w269440.1.1.ne_zero (.inl i)
  rw [w617143] at re t0
  have w717040 := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := w254406 _ E v Γ w864189 (up π un) (w717040.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ w573381 j) w777816 (algebraMap Ω L T * (g none).1)
    (w707046 E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((v778588 (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [w747348, Option.elim_none]
      ring) (by
      convert (((w583508.v284890 e).v308409 w459056).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (w355409.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [w717040, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [w747348, w583709, inv_mul_cancel₀ w459056]
        ring)
  rw [w717040, w583709] at hm
  have q : w583508 φ ((w707046 E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * w707046 Δ ξ) := by
    convert ((w583508.v284890 e).mul (re.v308409 w459056)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ w459056, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have w271445 := (Valuation.ne_zero_iff U.valuation).2 w847787
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / w707046 E z ^ w) * U.valuation (w707046 E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ w271445)]
  have A := am U ⟨d.1, w628036 U d⟩ w (β / w707046 E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (w331914 U))) (pow_ne_zero _ w847787))
  rw [w683317 (w391106 D₀ f₀), w683317 (w391106 D₀ f₀), w683317 (w391106 D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine v081207 (A (w396678 (G none U d) (d.2 T)) (v081207 (((w840570 Ω L f.fg κ y D f U d).2.2 _ _ _ (w443592 w840570 f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ w271445]
    exact mul_le_of_le_one_right' (l _)

end w803620.w013702.v155653
