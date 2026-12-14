import P.M05054
import P.M13032

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module NumberField Polynomial
open w581521.w234091 (w892880)
open w581521.LT.A.K (w997872 w399985 w346857 w315486 w033576)
open W (w748115 w039537 v699051)
open Algebra (adjoin)
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {h v : w295602 n K} {p : ℤ → Prop} {g g' A M : w427199 n K}
theorem w331815 (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem w678396 : v ∈ w997872 L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨w346857 ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine w315486 a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := w346857 ((w997872 L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (w399985 r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (w399985 (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (w315486 (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem w292339 (a : v ∈ wt L h 0) (b : v ∈ w997872 L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.w314679 L h (· = 0)
  have e1 := w346857 ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := w346857 ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (w399985 rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem w369883 : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : w063846} (𝔱 : w508236 D.n) (K)
def w563421 : Subalgebra K (w427199 D.n K) := adjoin K (ad D.L K '' (w972854 K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : w427199 D.n K}
theorem w596572 {b} (m : b ∈ Submodule.span K (w972854 K '' (𝔱 : Set _))) : ad D.L K b ∈ w563421 K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (w447472 D.L K) m)
theorem w788535 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ w563421 K 𝔱) : M.map f ∈ w563421 K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [w600122, w055028]⟩
  | algebraMap c =>
    rw [show (algebraMap K (w427199 D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem w780073 (c : D.w481399 𝔱 = 𝔱) (m : M ∈ w563421 K 𝔱) (m' : N ∈ w563421 K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← w343292, w824640, w172034, w860166.1 (c.ge u') t u, w824640, w611040, w757076]
theorem w470495 (re : w310641) {x} (p : D.w668408 𝔱 x) (c : D.w481399 𝔱 = 𝔱) (m : M ∈ w563421 K 𝔱) (a : Lie.v298013 D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := w788535 τ.toRingHom m
  have a' := w882432 τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (w954675.w825663 a'.2 (v449048 a').1) (w780073 c m' ?_)
    (w780073 c m' (w788535 (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [w108612]
  exact w788535 Complex.ofRealHom (w596572 p.2.2)
theorem w901646 (re : w310641) (c : M ∈ v325187 D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (w931455 τ.toRingHom c) (w931455 τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (w307637 fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, w650234 c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (w327887.1 c' _) (w155052 D.mem c' (w931455 (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : w063846} {l : ℕ} [Fact l.Prime] {ι : w271790 D₀ D} {ω : F →+* w427199 D.n ℚ} {e : w427199 D₀.n F}
  {P : w892880 D₀.n D.n F} {i : F →+* w564480 l} {ε : w427199 D.n ℚ_[l]} {a b : w295602 D.n ℚ_[l]} {p : ℤ → Prop}
namespace w682678
variable (h : w682678 ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, w794211 P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (w794211 P i a)) Q *ᵥ w794211 P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.w059037, mulVec_mulVec]
theorem w113260 (m : b ∈ w997872 D.L a p) : w794211 P i b ∈ w997872 D₀.L (w794211 P i a) p :=
  w678396.2 ((w678396.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (w794211 P i) q.2).trans (map_zero _))⟩)
theorem w733208 (t : w588642 P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (w794211 P i a)) Q *ᵥ w794211 P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (w327887.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem w762974 (t : w588642 P i ε) (u : ε *ᵥ b = b) (m : w794211 P i b ∈ w997872 D₀.L (w794211 P i a) p) : b ∈ w997872 D.L a p :=
  w678396.2 ((w678396.1 m).imp fun _ q => ⟨q.1, h.w733208 t u q.2⟩)
theorem w916966 (t : w588642 P i ε) (u : ε *ᵥ a = a) (m : v817048 D₀.L (w794211 P i a) = ⊤) : v817048 D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, w033576]
  refine add_mem (h.w762974 t (by rw [mulVec_mulVec, t.id]) (w033576.1 (m.ge trivial))) (LT.A.K.w624824 trivial ?_)
  rw [mulVec_sub, ← w741582 t.c, u, sub_self]
theorem v509967 (t : w588642 P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (w794211 P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.w733208 (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [w845727 t.c, ← w741582 t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem w288997 (x : w060009 ι) {g} (u : g ∈ v642264 D₀.L ℚ_[l]) : ∀ b, w794211 P i (x.ex _ g *ᵥ b) = g.map (w075445 l) *ᵥ w794211 P i b :=
  x.top (V := LinearMap.eqLocus (w794211 P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (w075445 l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ w794211 P i))
    fun X c b => show w794211 P i (x.ex _ g *ᵥ _) = g.map (w075445 l) *ᵥ w794211 P i _ by
      rw [mulVec_mulVec, w160964.1 (x.w733122 u) _ (w413334 c), ← mulVec_mulVec, mulVec_mulVec b, x.w999026 u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.w481399.ge (w327887.1 c)
      rw [h.w613781, h.w613781, h.v361912, h.v361912, mulVec_smul, w101144, mulVec_mulVec, mulVec_mulVec, w160964.1 (w544383 (w075445 l) u) _ h.w382967.1]
omit [Fact l.Prime] in
theorem w560527 {s : w427199 D₀.n F} (c : s * e = e * s) (a : w954675 D₀.L s) (o : IsOfFinOrder s) {𝔱 : w508236 D₀.n} {x} (p : D₀.w668408 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ w972854 F b = w972854 F b) : ∃ t, P * w246276 F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ v642264 D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.w268028 (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.v062926] at q
  obtain ⟨N, w314287, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.w376731 (by
    rw [w568596, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o w314287
    induction N with
    | zero => rw [pow_zero, pow_zero, w568596, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, w675402, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.w115801 (by
    rw [← w172034, ← w172034, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, w910061⟩ := h.w910061
  have m := w910061.2.2.2.1 x p.1
  refine ⟨t, q, w468310 (fun z => h.lt.w376731 ?_) ((mul_pow_sub_one w314287.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, w314287, o'⟩,
    w723328.2 fun X c => h.lt.w376731 ?_, f'⟩
  · rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← w824640, ← w824640, h.w168457, Matrix.mul_assoc, h.w168457, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← w172034, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← w528135, show w039537 (t * ι) x = w039537 ι x from (w934931 (W := LinearMap.eqLocus (w343542 (t * ι)).mulVecLin (w343542 ι).mulVecLin)).2
      (fun b u => (w506176 _ b).trans ((congrArg w729349 ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (w506176 _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.w481399.ge c
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem w883369 (t : w588642 P i ε) {h₁ : w295602 D₀.n (w564480 l)} {s : Finset (w295602 D₀.n (w564480 l))} (f : v817048 D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ w794211 P i b = w)
    (v : ∀ a ∈ s, v817048 D₀.L a = ⊤ ∧ ∀ b, Lie.w059037 D₀.L _ h₁ b = 0 → Lie.w059037 D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.w059037 D₀.L _ h₁ b = 0 → b ∈ Submodule.span (w564480 l) (s : Set _)) : w565168 D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.w059037 D.L _ a b = 0 → Lie.w059037 D₀.L _ (w794211 P i a) (w794211 P i b) = 0 := fun b q =>
    (h.w059037 a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.w916966 t a1 f, fun b w747348 w583709 => w747348 ▸ h.v233583 t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.w855738 b⟩ (z b w583709)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, w624511, rfl⟩
    exact Submodule.subset_span ⟨_, w327887.1 (mul_mem (h.w138154 f) (w327887.2 c)), s, s1, s2, w624511, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (w675402 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.w059037 D.L _ a b = 0 → Lie.w059037 D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.w059037 c b).trans ((v _ m).2 _ (z b q)))
      rwa [w845727 t.c, ← w741582 t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, w327887.1 (one_mem _), c, h.w916966 t c1 (v _ m).1, LT.A.K.w820623 (k a (w567354 a)), k,
      ((congrArg (· *ᵥ c) w568596).trans (one_mulVec c)).symm⟩, rfl⟩
end w682678
end w581521.E7
