import P.M17392

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Complex Module w581521.L w581521.w234091 w581521.E w581521.LT
open w926680 (w871141)

section
variable {l m n B B' : ℕ} {ψ ψ' : w892880 m n ℂ}
def w381785 (B : ℕ) (ψ : w892880 m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem w805087 (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem w381785.le (h : w381785 B ψ) (k : B ≤ B') : w381785 B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem w381785.v159054 (h : w381785 B ψ) : w381785 B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem w381785.mul {χ : w892880 n l ℂ} : w381785 B ψ → w381785 B' χ → w381785 (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem w847440 (A : w892880 m n ℤ) : w381785 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using w805087 (A i j)⟩
theorem w770747 : w381785 1 (0 : w892880 m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem w955051 {κ : Type} {s : Finset κ} {f : κ → w892880 m n ℂ} (h : ∀ i ∈ s, w381785 B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    w381785 (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (w805087 c)
theorem w363290 (A : w892880 m n ℚ) : ∃ B, w381785 B (w871141 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := w106430 A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ w805087 _⟩
theorem w381785.v964276 (h : w381785 B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : w381785 (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (w805087 b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {S : Submodule ℂ (w295602 n ℂ)} {S' : Submodule ℂ (w295602 n' ℂ)} {P : w427199 n ℂ}
  {e : w427199 n' ℂ} {A : w892880 n' n ℂ}
theorem w810146 (M : w427199 n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem v728609 (M : w427199 n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem w472768 {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((w810146 (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (v728609 _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, w253539, w223984⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨w253539, by rw [neg_lie, w223984, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, w223984, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem w881442 {x a b : w295602 n ℂ} (d : a ≠ 0) (h1 : w059037 L a b = x) (h2 : w059037 L x a = a + a) (h3 : w059037 L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ v027078 L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, w059037, w611040, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.w938564 (V := M.G L) t v0 u).1
    have := w472768 t v0 u
    have := w472768 t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (w810146 _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j w630743 w367541 using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (w810146 _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using w367541 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 w630743)).trans (Nat.mul_le_mul_right _ (by simpa using v728609 _)), ?_⟩
  rw [v027078, w891079, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl w367541))
theorem w609625.v219263 (h : w609625 L S P) (s : w496833 L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ w059037 L a b = x ∧ w059037 L x a = a + a ∧
    w059037 L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, w630743, w367541, w030712⟩ := h.v056009 s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := w784352 c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← w367541, w630743], by rw [← w367541, w630743], fun z => t.e_ne_zero (by rw [← w630743 (b.e i), z, map_zero]),
    by rw [← w030712, t.2], by rw [← w030712, t.3, two_nsmul, map_add], by rw [← w030712, t.4, two_nsmul, map_neg, map_add]⟩
theorem v308409 (s : w496833 L S) (s' : w496833 L' S') (h : w609625 L S P) (h' : w609625 L' S' e) (a1 : ∀ a b, A *ᵥ w059037 L a b = w059037 L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : w427199 n ℂ} {κ' : w427199 n' ℂ}
    (k : w825663 L ℂ * κ = 1) (k' : κ' * w825663 L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : w892880 n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * w825663 L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ w059037 L a b = w059037 L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.w221971]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have w207706 : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, w059037, mulVec_zero])) b w u z v)
  have w816711 : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨w059037 L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.v473848 s (s.sub c o.1), f1 c o.1, o.2, h'.v089970 s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, w731638⟩ : ∃ g : w892880 n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => w816711 (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have w969539 : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (w207706 _ (by
    rw [mulVec_sub, h.w221971, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, w731638, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, v027078 L ((P * κ * (fᵀ * w825663 L' ℂ * f)) *ᵥ b) a = v027078 L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.w537118, v027078, w198395, mulVec_mulVec _ (w825663 L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w198395]
  obtain ⟨z, t2⟩ := h.w847524 (P * κ * (fᵀ * w825663 L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, v027078, v027078, w519622, w519622, ← v027078, ← v027078, t1, ← w059037, ← w059037, h.v473848 s (s.sub a w), f1 a w]⟩
  have w823203 : ∀ a b, v027078 L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * v027078 L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, v027078, smul_dotProduct, smul_eq_mul]
  have w748634 : w825663 L' ℂ * (f * P) = z • (gᵀ * w825663 L ℂ) := Matrix.ext fun i j => by
    have := w823203 (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, w731638, h'.w537118, f2, v027078, v027078, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, w838305, w862646, w023185, w330657, w291764⟩ := h.v219263 s
  obtain ⟨m, m1, w066881, w894543⟩ := w881442 w862646 w023185 w330657 w291764
  obtain ⟨m', -, -, w258653⟩ := w881442 (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (w207706 a w838305) w862646) (by rw [← f1 a (w838305 ▸ h.le a), w023185])
    (by rw [← f1 x (x1 ▸ h.le x), w330657, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), w291764, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.w382957 s' (f2 _) fun w t => (w816711 w).elim fun c o => ?_)),
    g, g1, g2, w969539, m, m', m1, w066881, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), w059037, w605519, w550753, sub_mulVec, ← w059037, h.v089970 s (s.sub a u) (h.w221971 c), sub_self, neg_zero, mulVec_zero]
  · have := w823203 x x
    rw [x1, w894543, w258653, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← w748634, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, w969539]

variable {D : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ}
theorem w709852 {a b c : ℕ} (A : w892880 a b ℚ) (B : w892880 b c ℚ) : w871141 (A * B) = w871141 A * w871141 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w035405 (D : w063846) : w825663 D.L ℂ * w871141 (w825663 D.L ℚ)⁻¹ = 1 := by
  rw [show w825663 D.L ℂ = w871141 (w825663 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← w709852,
    mul_nonsing_inv _ (w084195 D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w770441 {m : ℕ} {A B : w892880 m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ w512442 D.n a = B *ᵥ w512442 D.n a) : ∀ a ∈ v015092 U, A *ᵥ a = B *ᵥ a :=
  (w121806 (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem w694301 (o : D.w496948 U y) (s : w496833 D.L (v015092 U)) {B : ℕ} (b : 0 < B) (h : ∀ P, w609625 D.L (v015092 U) P → w381785 B P) :
    ∃ N ≤ B ^ D.n, D.v699124 U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.v989340
  obtain ⟨N, n1, w570428, w074350⟩ := w955051 (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, w570428, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := w582146 U (fun _ => v286093.w458269 o) (w684624 a)
  have e1 : ∀ x ∈ v015092 U, v027078 D.L (w512442 D.n (w684624 a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((w121806 (S := LinearMap.ker (toBilin' (w825663 D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [w512442, w825663, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ w512442 D.n (w684624 a) = w512442 D.n v := by
    rw [sum_mulVec, ← t2 _ (w451526 v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.v253188 fun x => (((t1 P).1 u).w537118 _ _).trans
      (map_sub (w512442 D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have w694113 : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (w074350 i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (w805087 (a j)))))
  choose z hz using w694113
  have w033666 : w684624 z = (N : ℚ) • v := funext hz
  exact ⟨z, w033666 ▸ U.smul_mem _ v1, fun x u => by rw [w033666, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end w581521.w209888.R
