import P.M28501
import P.M06496
import P.M49510
import P.M22220
import P.M84019
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter w341306 w675311.w645178 w675311.B w675311.B.w339835 IntermediateField w439130.w733592
namespace w675311.D

theorem w669694 : v119115 → v071225 → v893284 → w262670 → w864786 := by
  intro w570199 cp w384715 hp K ι _ _ _ s p m x ψ τ f _ w465623 _ hF δ du
  classical
  have w412269 : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := w047994.v113546 h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, w513829⟩ : ∃ J : {u : Fin p → K // v882934 δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = v882934 δ u := ⟨_, fun _ => rfl⟩
  have w847787 : ∀ u, J u ≠ 0 := fun u => (w513829 u).trans_ne u.2.1
  have w629490 : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [w513829, v882934, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (w412269 δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * v122109 τ a / (J u * ξ) ^ m ∈ O) ∧
      (w767388 ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, w271445, w630743⟩ := w384715 ℚ K O _ p _ (Finset.univ.image z) o (w318923.v072991 τ w465623)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := w318923.w641148 O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = v882934 D fun i => z (I i) from rfl] at n hI
    obtain ⟨w367541, w030712⟩ := w630743 (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show v882934 D u = v882934 δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (w412269 D d1 _ (u1 i) a).1)] at w271445 w367541 w030712
    have v0 := O.valuation.pos_iff.2 w271445
    refine ⟨⟨u, w271445, u1⟩, _, div_ne_zero n w271445, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 w367541)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (w030712 (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [w513829, mul_div_cancel₀ _ w271445]
    exact hI m _ (hρ i)
  have w807418 : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * v122109 τ a / (J u * ξ) ^ m ∈ O → f * v122109 τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : w135607 τ f := w318923.v784864 _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (w807418 O u ξ 0 a b (c 0)) (pow_mem (o _ (w629490 u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (w847787 u)), show v122109 τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ w135607 τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have w967804 : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have w736987 : ∀ a, v122109 τ a ∈ L := Fin.cases (one_mem L) fun a => w967804 _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have w778375 : ∀ u a, f * v122109 τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (w736987 a)) (pow_mem (w967804 _ (w629490 u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := v738330 w570199.w952221 hp (fun u => Finset.univ.image fun a => (⟨_, w778375 u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := w047994.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (w807418 O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * v122109 τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := w700363 fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (v651521 n0).2 c2⟩,
        fun O' h _ r => ((v651521 n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases w915672 : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (w407519 O o c2 _)).lt_of_ne fun r => w915672 ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, w247127, w187560, w850106⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * v122109 τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ w247127 b, fun i => k O' h.1 _ (w187560 i) (c i), (d ⟨c2, w915672⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨w247127, r⟩)) fun r i => (w318923.v482476 _ _).2
        (((w318923.v482476 _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (w850106 i).1) (k O' h.1 _ (w850106 i).2)))⟩⟩
  choose A A' n u ξ n0 w988070 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, w823203, w748634, w874698⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, v122109 τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * v122109 τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * v122109 τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨w513829 _, w847787 _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, w000881⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * v122109 τ a / y ^ m ∈ B → v (ev f * ev (v122109 τ a)) = v (ev (f * v122109 τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← w254328 w000881 (hB _ t2 ((hL f).2 lo)) (hB _ (w823203 a) (w736987 a)), show ev y ^ m = ev (y ^ m) from
      ((w000881 (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (w000881 ⟨y, r⟩).symm))).symm, ← w254328 w000881 t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (w748634 u r).1 (w967804 _ (w629490 u))
  have w889255 := fun u r a => hB _ ((w748634 u r).2.1 a) (w778375 u a)
  obtain ⟨ar, w962180⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => w000881 ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun w173738 => ⟨?_, fun w685942 v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (w847787 _) (w889255 _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (w889255 _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := w962180 w173738
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (w847787 _) (w889255 _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (w779048 w173738 (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (w889255 _ (S0 r) a)))
  · obtain ⟨O, o⟩ := v485645 B.toSubring φ w173738
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [w000881 ⟨y, r⟩]; exact o ⟨y, r⟩
    have w187344 : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((w685942 y a).resolve_left r).elim fun d z =>
      (v651521 fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have w625762 := fun i => (hx i).1
    obtain ⟨w456038, w475049, w303567⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (w779048 w173738 ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((w000881 (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (w625762 i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (w407519 B B.algebraMap_mem w625762 _)).2.1 z).ne (w897844 w000881 w625762 _ ▸ hψ)⟩
    have r' := S1 _ r
    have w747348 := w187344 _ (w874698 _ r).1 w456038
    have w583709 := fun a => w187344 _ ((w874698 _ r).2 a) (w475049 a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' w475049 w303567 w583709
    rcases w303567 with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ w747348).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') w747348) (mul_ne_zero (w847787 _) (w988070 _)) (w583709 a), w254328 w000881 (JB _ r') w747348]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (w583709 a)).1.1 (w475049 a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((w748634 _ r').2.2 i) (w967804 _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (w847787 _) (w889255 _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (w889255 _ r' a)).1.1 (w807418 O _ _ a (w988070 _) w456038 (w475049 a)))
end w675311.D
