import P.M87876

set_option autoImplicit false
noncomputable section
namespace w259781.w038401
open E291425 w955610 w803620 Set Filter
section points
variable {R E ι : Type} [Field R] [Field E] {G G' : Finset R} {p : R → E}
theorem mono (h : w300491 ℤ G p) (s : G' ⊆ G) : w300491 ℤ G' p := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.2 s))), fun a => ?_⟩
  rw [AlgHom.comp_apply, e, Subalgebra.coe_inclusion]
def w265173 (G : Finset R) : Submonoid R where
  carrier := {g | g ∈ Algebra.adjoin ℤ (G : Set R) ∧ g⁻¹ ∈ Algebra.adjoin ℤ (G : Set R)}
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
  one_mem' := ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
theorem hom (h : w300491 ℤ G p) : p 0 = 0 ∧ p 1 = 1 ∧ (∀ a ∈ w265173 G, ∀ b ∈ w265173 G, p (a * b) = p a * p b) ∧ (∀ a ∈ w265173 G, ∀ n : ℕ, p (a ^ n) = p a ^ n) ∧ ∀ a ∈ w265173 G, a ≠ 0 → p a ≠ 0 := by
  obtain ⟨φ, e⟩ := h
  have m : ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ b ∈ Algebra.adjoin ℤ (G : Set R), p (a * b) = p a * p b := fun a ha b hb =>
    (e (⟨a, ha⟩ * ⟨b, hb⟩)).symm.trans ((map_mul φ _ _).trans (congrArg₂ (· * ·) (e _) (e _)))
  have o : p 1 = 1 := (e 1).symm.trans (map_one φ)
  exact ⟨(e 0).symm.trans (map_zero φ), o, fun a ha b hb => m a ha.1 b hb.1, fun a ha n => (e (⟨a, ha.1⟩ ^ n)).symm.trans ((map_pow φ _ _).trans (congrArg (· ^ n) (e _))),
    fun a ha n => left_ne_zero_of_mul_eq_one (b := p a⁻¹) (by rw [← m a ha.1 _ ha.2, mul_inv_cancel₀ n, o])⟩
theorem w908866 {Z : Set R} (h : Z.Finite) (G₀ : Finset R) : ∃ G, G₀ ⊆ G ∧ ∀ a ∈ Z, a ∈ w265173 G := by
  classical
  exact ⟨G₀ ∪ (h.toFinset ∪ h.toFinset.image (·⁻¹)), Finset.subset_union_left, fun a m => ⟨Algebra.subset_adjoin (by simp [m]), Algebra.subset_adjoin (by simp [m])⟩⟩
theorem v387518 (w690420 : w592593) (h : w300491 ℤ G p) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) : ∃ O : ValuationSubring R,
    ∀ a ∈ w265173 G, ∀ b ∈ w265173 G, O.valuation a ≤ O.valuation b ↔ w (p a) ≤ w (p b) := by
  obtain ⟨O, e⟩ := w690420 R E G p w.valuationSubring h
  obtain ⟨z, -, -, -, n⟩ := hom h
  refine ⟨O, fun a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | w277002
  · rw [z, map_zero, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero]
    exact ⟨fun u => u ▸ z, fun u => by_contra fun v => n a ha v u⟩
  · exact (e a ha.1 b hb.1 (n b hb w277002)).trans (w.isEquiv_valuation_valuationSubring _ _).symm
theorem w288154 {Z : Set R} (h : Z.Finite) : ∃ Y : Finset R, ∀ O O' : ValuationSubring R, (∀ y ∈ Y, y ∈ O ↔ y ∈ O') →
    ∀ a ∈ Z, ∀ b ∈ Z, O.valuation a ≤ O.valuation b ↔ O'.valuation a ≤ O'.valuation b := by
  refine ⟨(h.image2 (· / ·) h).toFinset, fun O O' e a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | w277002
  · simp
  have r : ∀ O : ValuationSubring R, O.valuation a ≤ O.valuation b ↔ a / b ∈ O := fun O => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w277002))]
  rw [r, r, e _ ((Finite.mem_toFinset _).2 (mem_image2_of_mem ha hb))]
theorem w795022 [Fintype ι] [Nonempty ι] (O : ValuationSubring R) (y : ι → R) : ∃ i, w874281 O y = O.valuation (y i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2
theorem v738330 (w115587 : w162231) {Ω B σ κ : Type} [Field Ω] [CharZero Ω] [Algebra Ω R] [Finite ι] [Finite σ] [Fintype κ] (J : Set ι) (x : ι → R) (u : B → σ → R) (F : R) (W : B → κ → R)
    (h : ∀ O, Over Ω O → ∃ β, (w932892 J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧ ∃ l, O.valuation F ≤ O.valuation (W β l)) : ∃ (U : Finset B) (T : Finset Ω),
      ∀ O : ValuationSubring R, ∃ β ∈ U, ((∀ c ∈ T, algebraMap Ω R c ∈ O) → w932892 J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧
        ∃ c, (c = 1 ∨ c ∈ T) ∧ ∃ l, O.valuation F ≤ O.valuation (algebraMap Ω R c * W β l) := by
  classical
  obtain ⟨U, T, a⟩ := (w115587 Ω R).1 B _ (fun β => (w288154 ((((finite_range x).union (finite_range (u β))).union (finite_range (W β))).insert F |>.insert 1)).imp fun Y e O O' y q =>
    ⟨fun o j => by
      have := q.1 (o.imp fun i w => ⟨w.1, fun l => (e O O' y _ (by simp) _ (by simp)).2 (w.2 l)⟩) j
      rw [← map_one O.valuation] at this
      rw [← map_one O'.valuation]
      exact le_antisymm ((e O O' y _ (by simp) _ (by simp)).1 this.le) ((e O O' y _ (by simp) _ (by simp)).1 this.ge),
    q.2.imp fun l w => (e O O' y _ (by simp) _ (by simp)).1 w⟩) h
  obtain ⟨T', b⟩ := (w115587 Ω R).2 (U × κ) (fun q => W q.1 q.2) F fun O o => by
    obtain ⟨β, m, -, l, w⟩ := a O fun c _ => o c
    exact w.trans (Finset.le_sup (f := fun q : U × κ => O.valuation (W q.1 q.2)) (Finset.mem_univ (⟨β, m⟩, l)))
  obtain ⟨β₀, m₀, -, l₀, -⟩ := a ⊤ fun _ _ => ValuationSubring.mem_top _
  have : Nonempty (U × κ) := ⟨⟨β₀, m₀⟩, l₀⟩
  refine ⟨U, T ∪ T', fun O => ?_⟩
  by_cases o : ∀ c ∈ T, algebraMap Ω R c ∈ O
  · obtain ⟨β, m, q, l, w⟩ := a O o
    exact ⟨β, m, fun _ => q, 1, .inl rfl, l, by rwa [map_one, one_mul]⟩
  obtain ⟨q, e⟩ := w795022 O fun q : U × κ => W q.1 q.2
  obtain ⟨c, c1, c2⟩ : ∃ c, (c = 1 ∨ c ∈ T ∪ T') ∧ w803620.ht (fun c : T' => algebraMap Ω R c) O ≤ O.valuation (algebraMap Ω R c) := by
    rcases le_total (w874281 O fun c : T' => algebraMap Ω R c) 1 with w | w
    · exact ⟨1, .inl rfl, by rw [map_one, map_one]; exact max_le le_rfl w⟩
    obtain ⟨c, -⟩ := (Finset.le_sup_iff (zero_lt_one' O.ValueGroup)).1 w
    have : Nonempty T' := ⟨c⟩
    obtain ⟨c, e⟩ := w795022 O fun c : T' => algebraMap Ω R c
    exact ⟨c, .inr (Finset.mem_union_right _ c.2), max_le (w.trans e.le) e.le⟩
  exact ⟨q.1, q.1.2, fun w => (o fun c m => w c (Finset.mem_union_left _ m)).elim, c, c1, q.2, (b O).trans (by rw [map_mul, e]; exact mul_le_mul_left c2 _)⟩
end points
section w265778
variable {k E B σ ι α β τ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [w030724 k E] [Fintype ι] [Fintype α] [Fintype β]
theorem w481299 {f : τ → ℤ} (h : (Function.support f).Finite) : ∀ᶠ S : Finset τ in atTop, ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  (eventually_ge_atTop h.toFinset).mono fun _ hS => finsum_eq_sum_of_support_subset f fun _ w573381 => hS (h.mem_toFinset.2 w573381)
omit [IsAlgClosed k] [CharZero k] [w030724 k E] in
theorem w797381 (v : w877358 k E) {F x₀ c j : E} {a : α → E} {x : ι → E} {l : α} {i : ι} {A m : ℕ} (w042989 : F ≠ 0) (x0 : x₀ ≠ 0) (w160042 : 0 < A)
    (h : v.val (F ^ A * x₀) ≤ v.val (c * ((a l * j ^ m) ^ A * x i))) : v.v121985 c + (A * (v.w723818 a + m * v.v121985 j) + v.w723818 x) ≤ A * v.v121985 F + v.v121985 x₀ := by
  have n := mul_ne_zero (pow_ne_zero A w042989) x0
  have n' : c * ((a l * j ^ m) ^ A * x i) ≠ 0 := fun z => n (by rwa [z, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨n1, w570428⟩ := mul_ne_zero_iff.1 n'
  obtain ⟨w074350, w809400⟩ := mul_ne_zero_iff.1 w570428
  obtain ⟨w888237, w539055⟩ := mul_ne_zero_iff.1 (ne_zero_pow w160042.ne' w074350)
  rw [v.v994837 n, v.v994837 n', WithZero.exp_le_exp, neg_le_neg_iff, v.v232594 n1 w570428, v.v232594 w074350 w809400, v.v232594 (pow_ne_zero A w042989) x0, v.v182947, v.v182947, v.v232594 w888237 w539055, v.v182947] at h
  have a1 := mul_le_mul_of_nonneg_left ((v.v364476 w888237).1 (v.w403476 a l)) (Int.natCast_nonneg A)
  have a2 := (v.v364476 w809400).1 (v.w403476 x i)
  linarith
theorem w672876 [Finite B] [Finite σ] {J : Set ι} {x : ι → E} {j₀ : ι} (hj : j₀ ∈ J) (x0 : x j₀ ≠ 0) (f : β → E) (a : α → E) (j : B → E) (u : B → σ → E) (T : Finset τ) (c : τ → E)
    (A m : ℕ) (b : w877358 k E → B) (h : ∀ v : w877358 k E, ((∀ t ∈ T, 0 ≤ v.v121985 (c t)) → w932892 J v.val x → ∀ i, v.v121985 (u (b v) i) = 0) ∧
      A * (v.w723818 a + m * v.v121985 (j (b v))) + v.w723818 x ≤ A * v.w723818 f + v.v121985 (x j₀) + ∑ t ∈ T, max (-v.v121985 (c t)) 0) :
    A * E291425.ht k f ≤ A * E291425.ht k a + A * m * ∑ᶠ v, v807956 (j (b v)) (u (b v)) v + E291425.ht k x + (A * m + 1) * ∑ t ∈ T, (v957260 k (c t) : ℤ) + A * m * v655071 k J x := by
  classical
  have f1 : (Function.support fun v => v807956 (j (b v)) (u (b v)) v).Finite :=
    (finite_iUnion fun β => (w113498 (k := k) (j β)).union (finite_iUnion fun i => w113498 (k := k) (u β i))).subset fun v m => mem_iUnion.2 ⟨b v, by
      by_contra n
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_not] at n
      exact m (by simp only [v807956, n.1, n.2, ↓reduceIte, neg_zero, sub_zero])⟩
  have f2 : {v : w877358 k E | ¬ w932892 J v.val x}.Finite := Finite.subset (w547802 (k := k) x (x j₀)) fun v m z =>
    m ⟨j₀, hj, fun i => by rw [v.v994837 x0, sub_eq_zero.1 z]; exact v.w403476 x i⟩
  obtain ⟨S, ⟨s1, s2⟩, ⟨w624511, w886459⟩, w407511⟩ := (((w481299 (w547802 (k := k) f 1)).and (w481299 (w547802 (k := k) a 1))).and (((w481299 f1).and (w481299 (w547802 (k := k) x (x j₀)))).and
    ((eventually_all_finset T).2 fun t _ => w481299 (w070251 (k := k) (c t))))).exists
  have e : ∑ t ∈ T, (v957260 k (c t) : ℤ) = ∑ v ∈ S, ∑ t ∈ T, max (-v.v121985 (c t)) 0 := (Finset.sum_congr rfl fun t m => (w710257 (c t)).symm.trans (w407511 t m)).trans Finset.sum_comm
  have q : (∑ v ∈ S, if ¬ w932892 J v.val x then 1 else 0 : ℤ) ≤ v655071 k J x := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    exact Int.ofNat_le.2 (ncard_le_ncard (fun v m => (Finset.mem_filter.1 m).2) f2)
  have p : (0 : ℤ) ≤ A * m := by positivity
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left q p) _)
  rw [w417183 f 1, w417183 a 1, w417183 x (x j₀), s1, s2, w624511, w886459, e]
  simp only [Finset.mul_sum S, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w586492 : ∀ t ∈ T, 0 ≤ max (-v.v121985 (c t)) 0 := fun _ _ => le_max_right _ _
  have g : -v.v121985 (j (b v)) ≤ v807956 (j (b v)) (u (b v)) v + ∑ t ∈ T, max (-v.v121985 (c t)) 0 + if ¬ w932892 J v.val x then 1 else 0 := by
    have := Finset.sum_nonneg w586492
    unfold v807956
    split_ifs with y y' <;> try omega
    obtain ⟨t, m, w⟩ : ∃ t ∈ T, v.v121985 (c t) < 0 := by
      by_contra! n
      exact y.elim fun i z => z ((h v).1 n (by tauto) i)
    have := Finset.single_le_sum w586492 m
    omega
  have := mul_le_mul_of_nonneg_left g p
  have := (h v).2
  rw [v.v976526]
  linarith
end w265778
theorem fin {A m C C' g h h' n : ℕ} {f a x l : ℤ} {ε z : ℝ} (w160042 : 0 < A) (m0 : 0 < m) (e : 1 ≤ ε * A) (x0 : 0 ≤ x) (hh : h' ≤ h) (c : m * C + m + 1 ≤ C')
    (h1 : A * f ≤ A * a + A * m * l + x + (A * m + 1) * (h : ℤ) + A * m * n) (h2 : (l : ℝ) ≤ ε / m * z + C * (g + h')) : (f : ℝ) ≤ m * n + a + ε * (x + z) + C' * (g + h) := by
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast w160042
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have h1 : (A * f : ℝ) ≤ A * a + A * m * l + x + (A * m + 1) * h + A * m * n := by exact_mod_cast h1
  have hh : (h' : ℝ) ≤ h := by exact_mod_cast hh
  have c : (m * C + m + 1 : ℝ) ≤ C' := by exact_mod_cast c
  have h3 : (m * l : ℝ) ≤ ε * z + m * C * (g + h) := by
    have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hh _) C.cast_nonneg) _)) m1.le
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ m1.ne', ← mul_assoc] at this
  have h4 := mul_le_mul_of_nonneg_right e (Int.cast_nonneg (R := ℝ) x0)
  have h5 := mul_le_mul_of_nonneg_right A1 h.cast_nonneg
  have w911673 := mul_le_mul_of_nonneg_left h3 A.cast_nonneg
  have h7 := mul_le_mul_of_nonneg_right c (add_nonneg g.cast_nonneg h.cast_nonneg)
  have w376869 : (0 : ℝ) ≤ (m + 1) * g := by positivity
  have w004267 : (f : ℝ) ≤ a + (ε * z + m * C * (g + h)) + ε * x + (m + 1) * h + m * n := le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le A1)
  linarith

theorem w465945 (w303946 : w259781.w815774) (w115587 : w259781.w162231) (w690420 : w259781.w592593) (w778072 : w259781.w743580) : w259781.w003348 := by
  classical
  intro Ω R _ _ _ _ n z D co ι α _ _ J x j₀ hj x0 m m0 a a0 s f hf ε e0
  obtain ⟨A, hA⟩ := exists_nat_gt ε⁻¹
  have w160042 : 0 < A := Nat.cast_pos.1 ((inv_pos.2 e0).trans hA)
  have : Nonempty α := (Function.ne_iff.1 a0).nonempty
  have : Nonempty ι := ⟨j₀⟩
  choose U T hU using fun i => v738330 (Ω := Ω) w115587 J x (fun β : {u : Fin n → R // w527511 D u ≠ 0} => β.1) (f i ^ A * x j₀)
    (fun β (q : α × ι) => (a q.1 * w527511 D β.1 ^ m) ^ A * x q.2) fun O o => by
      obtain ⟨u, u0, u1, w780697⟩ := w303946 Ω R n z D co ι α J x j₀ hj x0 m m0 a a0 (f i) (hf i) A w160042 O o
      obtain ⟨l, e⟩ := w795022 O a
      obtain ⟨l', e'⟩ := w795022 O x
      exact ⟨⟨u, u0⟩, u1, (l, l'), w780697.trans_eq (by simp only [e, e', map_mul, map_pow])⟩
  obtain ⟨G₀, T₀, C, H⟩ := w778072 Ω R n z D co (Σ i, U i) (fun β => β.2.1.1) (fun β => β.2.1.2) (ε / m) (by positivity)
  obtain ⟨T', t0, t1⟩ : ∃ T' : Finset Ω, T₀ ⊆ T' ∧ ∀ i, T i ⊆ T' :=
    ⟨T₀ ∪ Finset.univ.biUnion T, Finset.subset_union_left, fun i => (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)).trans Finset.subset_union_right⟩
  obtain ⟨G, w586492, g1⟩ := w908866 (((finite_range x).union ((finite_range a).union (finite_range f))).union ((T'.finite_toSet.image (algebraMap Ω R)).union
    ((finite_range fun β : Σ i, U i => w527511 D β.2.1.1).union (finite_range fun q : (Σ i, U i) × Fin n => q.1.2.1.1 q.2)))) G₀
  have w507285 : ∀ i, x i ∈ w265173 G := fun i => g1 _ (.inl (.inl ⟨i, rfl⟩))
  have ga : ∀ i, a i ∈ w265173 G := fun i => g1 _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have w341874 : ∀ i, f i ∈ w265173 G := fun i => g1 _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have gc : ∀ c ∈ T', algebraMap Ω R c ∈ w265173 G := fun c m => g1 _ (.inr (.inl ⟨c, m, rfl⟩))
  have gj : ∀ i, ∀ β ∈ U i, w527511 D β.1 ∈ w265173 G := fun i β m => g1 _ (.inr (.inr (.inl ⟨⟨i, β, m⟩, rfl⟩)))
  have w884060 : ∀ i, ∀ β ∈ U i, ∀ j, β.1 j ∈ w265173 G := fun i β m j => g1 _ (.inr (.inr (.inr ⟨(⟨i, β, m⟩, j), rfl⟩)))
  refine ⟨G, T', m * C + m + 1, fun k E _ _ _ _ _ _ p hp => ?_⟩
  obtain ⟨-, p1, pm, pp, w153357⟩ := hom hp
  have n1 := w552000 (k := k) (p ∘ x)
  rcases eq_or_ne (p ∘ f) 0 with w085608 | w085608
  · have n1 : (0 : ℝ) ≤ E291425.ht k (p ∘ x) := Int.cast_nonneg n1
    have w570428 : (0 : ℝ) ≤ E291425.ht k (p ∘ a) := Int.cast_nonneg (w552000 _)
    simp only [w085608, E291425.ht, w504514, neg_zero, finsum_zero, Int.cast_zero] at n1 w570428 ⊢
    positivity
  have : ∀ v : w877358 k E, ∃ β : Σ i, U i, ((∀ t ∈ T', 0 ≤ v.v121985 (p (algebraMap Ω R t))) → w932892 J v.val (p ∘ x) → ∀ i, v.v121985 (p (β.2.1.1 i)) = 0) ∧
      A * (v.w723818 (p ∘ a) + m * v.v121985 (p (w527511 D β.2.1.1))) + v.w723818 (p ∘ x) ≤ A * v.w723818 (p ∘ f) + v.v121985 (p (x j₀)) + ∑ t ∈ T', max (-v.v121985 (p (algebraMap Ω R t))) 0 := fun v => by
    obtain ⟨i, i0, w674330⟩ := v.w792584 w085608
    obtain ⟨O, e⟩ := v387518 w690420 hp v.val
    obtain ⟨β, w277002, w747348, c, c1, q, w⟩ := hU i O
    refine ⟨⟨i, β, w277002⟩, fun y o j => ?_, ?_⟩
    · have := w747348 (fun c m => by
        rw [← O.valuation_le_one_iff, ← map_one O.valuation, e _ (gc c (t1 i m)) _ (one_mem _), p1, map_one]
        exact v.w000389.1 (v.w520643.2 (.inr (y c (t1 i m))))) (o.imp fun l w => ⟨w.1, fun l' => (e _ (w507285 l') _ (w507285 l)).2 (w.2 l')⟩) j
      rw [← map_one O.valuation] at this
      have := le_antisymm ((e _ (w884060 i β w277002 j) _ (one_mem _)).1 this.le) ((e _ (one_mem _) _ (w884060 i β w277002 j)).1 this.ge)
      rw [w877358.v121985, this, p1, map_one, WithZero.log_one, neg_zero]
    have c2 : algebraMap Ω R c ∈ w265173 G := c1.elim (fun u => by rw [u, map_one]; exact one_mem _) fun u => gc c (t1 i u)
    have w915672 : -v.v121985 (p (algebraMap Ω R c)) ≤ ∑ t ∈ T', max (-v.v121985 (p (algebraMap Ω R t))) 0 := c1.elim
      (fun u => by rw [u, map_one, p1, v.v976526]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _) fun u => (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun t => max (-v.v121985 (p (algebraMap Ω R t))) 0) (fun _ _ => le_max_right _ _) (t1 i u))
    have w630743 := pow_mem (gj i β w277002) m
    have w367541 := mul_mem (ga q.1) w630743
    have w030712 := mul_mem (pow_mem w367541 A) (w507285 q.2)
    have w := (e _ (mul_mem (pow_mem (w341874 i) A) (w507285 j₀)) _ (mul_mem c2 w030712)).1 w
    rw [pm _ (pow_mem (w341874 i) A) _ (w507285 j₀), pp _ (w341874 i), pm _ c2 _ w030712, pm _ (pow_mem w367541 A) _ (w507285 q.2), pp _ w367541, pm _ (ga q.1) _ w630743, pp _ (gj i β w277002)] at w
    have := w797381 v (a := p ∘ a) (x := p ∘ x) i0 (w153357 _ (w507285 j₀) x0) w160042 w
    rw [← w674330]
    dsimp only at this ⊢
    linarith
  choose b hb using this
  have h1 := w672876 hj (x := p ∘ x) (w153357 _ (w507285 j₀) x0) (p ∘ f) (p ∘ a) (fun β : Σ i, U i => p (w527511 D β.2.1.1)) (fun β => p ∘ β.2.1.1) T' (fun t => p (algebraMap Ω R t)) A m b hb
  rw [← Nat.cast_sum] at h1
  exact fin w160042 m0 ((inv_le_iff_one_le_mul₀' e0).1 hA.le) n1 (Finset.sum_le_sum_of_subset t0) le_rfl h1 (H k E p (mono hp w586492) b)
end w259781.w038401
