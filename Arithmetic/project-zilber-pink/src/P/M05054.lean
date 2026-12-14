import P.M06748
import P.M77000

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module NumberField
open w581521.w234091 (w892880 w143237 w680328)
open scoped w581521.E.w590302
open W (w748115 w039537 v699051)
variable {F : Type} [Field F] [NumberField F] {D₀ D : w063846} {α β : w271790 D₀ D} {y : w295602 D₀.n ℝ} {U : w508236 D.n}
theorem w390879 (a : w949582 D₀.L D.L α) (b : w949582 D₀.L D.L β) (e : w039537 α y = w039537 β y) : ∀ x ∈ D₀.v804134 y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ w398963 U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.w059037, b.w059037, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    w990276.2 fun φ => (w717446 φ α y).symm.trans ((congrArg _ e).trans (w717446 φ β y))⟩
theorem w104933 (f : Top.w042895 D U) {V : w508236 D.n} (h : ∀ ω ∈ v325187 D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : w295602 D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (w327887.2 w) x u)) trivial
theorem w326862 {U₀ : w508236 D₀.n} (f : Top.w042895 D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.w137743 D₀, ∃ ω' : w427199 D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (w104933 f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (w327887.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem w135063 (f : Top.w042895 D U) (K : Type) [Field K] [CharZero K] : ∃ (A : w427199 D.n ℚ) (G : w427199 D.n K →ₗ[K] w427199 D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ v642264 D.L K, G (g * w246276 K A) = g := by
  obtain ⟨A, A1, A2⟩ := w370625 U
  choose φ h using fun j => w887737 (V := w293067 D.L (w246276 K A)) (fun v => w621389 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← w172034, ← w172034]
    exact w240190 (w413334 (w327887.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (w160964.1 q)) p).trans (by simp)⟩
theorem v831783 (w357546 : Top.w042895 D U) (f : w295602 D.n ℚ → w295602 D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ v325187 D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using w104933 w357546 (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [w512220, w512220, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [w611040]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [w758509, w758509, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [w112261 w, w112261 w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => w304938 D.mem (ext_iff_mulVec.2
    (w104933 w357546 (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (w845727 c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (w845727 c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [w512220, w512220, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [w758509, w758509, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, w327887.2 (w104933 w357546 (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ w447472 D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ w447472 D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [w112261 w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [w112261 w, w343292, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (w357546.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : w271790 D₀ D} {ω : F →+* w427199 D.n ℚ} {e : w427199 D₀.n F} {P : w892880 D₀.n D.n F} {j : F →+* w564480 l}
  {ε : w427199 D.n ℚ_[l]}
theorem w682678.w779582 (h : w682678 ι ω e P) (w357546 : Top.w042895 D U) {z} (n : D.w496948 U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* w564480 l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : w427199 D₀.n (w564480 l), ∀ u ∈ U, w794211 P j (w827376 u) = Θ *ᵥ w794211 P i (w827376 u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have w723876 : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ w972854 F _ = b • P *ᵥ w972854 F x by
    rw [← w172034, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ w825663 D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ w825663 D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using w582146 U fun w u => v286093.w458269 n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (v286093.w458269 n
      (sub_mem (p1 _) (w357546.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, w845727 (h.w138154 b), w519622, w519622, ← p2 _ _ (w357546.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := v831783 w357546 (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [w605519, ← q z v, ← q x u]
      exact sub_eq_zero.1 (v286093.w458269 n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, w605519 x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.w481399.ge (w327887.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (w295602 D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ w723876 b u⟩⟩
  let B := finBasis E M
  choose u u1 w780697 using fun k => (B k).2
  let N : w892880 D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have w733006 : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun w277002 => by
    have w617143 : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, w723876, w780697, mul_smul, ← Finset.smul_sum, ← w733006]
      exact (congrArg _ z).trans (smul_zero _))
    have w020316 : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := v286093.w458269 n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, w617143, zero_dotProduct]
    have w209388 := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ w020316
      simp only [map_sum, w723876, w780697, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ w277002] at w209388
    refine B.ne_zero k (Subtype.ext ((w780697 k).symm.trans ((congrArg ρ (v286093.w458269 n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, w209388, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (w104933 w357546 fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.w481399.ge (w327887.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [w733006]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* w564480 l, w794211 P i (w827376 x) = i ∘ ρ x := fun i =>
      (congrArg _ ((w055028 (w075445 l) x).trans (w055028 i x).symm)).trans (w101144 i P _).symm
    rw [p, p, ← mulVec_mulVec, ← w101144, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, w101144]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem w529718 (s : v699051 D) (t : w060009 ι) (w357546 : Top.w042895 D₀ (D₀.v804134 y)) (n : D.w496948 U (w039537 ι y)) (z : U ≠ ⊥) : Top.w042895 D U := by
  have k : D₀.v804134 y ≤ (w831843 D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.w168457.w059037]; exact w575394 _ u _ v, w990276.2 fun φ => w842896.2 fun b v => by
      rw [mulVecLin_apply, ← w717446, ← w194913]; exact w990276.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ v325187 D.L ℚ, ∀ a ∈ w831843 D.L U, X *ᵥ a ∈ w831843 D.L (v657442 D U) := fun X c a u => w842896.2 ((Submodule.span_le
    (p := (v657442 D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, w327887.1 (mul_mem c
      (w327887.2 c')), _, w842896.1 u b v, by rw [q, mulVecLin_apply, w112261 c, ← mulVec_mulVec, ← w845727 (w327887.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (v657442 D U) fun x => w842896.1 (t.top (K := ℚ) (fun X c => w104933 w357546 (V := (w831843 D.L (v657442 D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ w831843 D.L (v657442 D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, w327887.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.w481399 (w327887.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (w327887.2 c'')) _ (k u)
theorem w682678.gen (ul : w835103) (h : w682678 ι ω e P) (t : w588642 P j ε) (pl : v921748 D ε)
    (w397363 : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* w564480 l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (w357546 : Top.w042895 D₀ (D₀.v804134 y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : v893965 D M ε (w039537 ι y) := by
  obtain ⟨X, w910061⟩ := h.w910061
  obtain ⟨x⟩ := w099150 w910061 h.w395834
  have w910872 : ∀ α ∈ w265173 D l M, α ∈ v642264 D.L ℚ := fun α u => w723328.2 (ul D l M Fact.out m c α u)
  refine ⟨w910061.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z w504903 => ?_⟩
  · rw [x.v584265 (K := ℚ) (w910872 α u.1.1) (one_mem _) ((w326862 w357546 (w390879 (x.w168457.mul u.1.1.1.1) x.w168457 ((w528135 _ _ _).trans u.2)) fun ω w =>
      (x.w481399 w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, w723328.1 (w910872 α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [w692049.w277309], by simp [w692049.w277309]⟩
  · have w338389 := w529718 h.w942729 x w357546 n.1 z
    obtain ⟨F₄, f, q⟩ := h.w779582 (l := l) w338389 n.1 w504903
    obtain ⟨i, d, s⟩ := w397363 F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (w827376 '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (w794211 P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          w794211 P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ w794211 P i b.1 = 0 from ?_)))
        rw [z, h.w775305 t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := w135063 w338389 ℚ_[l]
    obtain ⟨R, w669257, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), w246276 _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (w695490.v596482 (l := l))
    have w236842 : ∀ g ∈ w265173 D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * w590302.v083616 ℚ_[l] g‖ ≤ 1 → ‖w590302.v083616 ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (w661603 (w910872 g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right w669257.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← w480835]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, w172034]
      rw [show w590302.v083616 ℚ_[l] g *ᵥ _ = _ from w172034 g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, w780697, w991243⟩ := (w695490.w177809 pl).1 u.1
    refine (w695490.w039603 u1).2 ⟨w236842 α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) w780697, w236842 _ (w695490.w203602 u1) (fun a v => ?_) w991243⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end w581521.E7
