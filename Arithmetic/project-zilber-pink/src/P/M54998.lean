import P.M21989

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w544874
open Matrix w581521.L
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : w508236 D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : w508236 E.n}

theorem w308360 (φ : ℝ →ₗ[ℚ] ℚ) (a : w295602 D.n ℝ) (b : w295602 D'.n ℝ) : φ ∘ w426023 e a b = w426023 e (φ ∘ a) (φ ∘ b) := w626122 a b φ
theorem w577332 {n : ℕ} {a b : w295602 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def w887010 : w295602 D.n ℚ →ₗ[ℚ] w295602 E.n ℚ := (w900012 ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem w357954 (g : w265480 e U α G) {a : w295602 D.n ℚ} {b : w295602 D'.n ℚ} : w426023 e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (w584070 a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem w953947 (g : w265480 e U α G) {a : w295602 D.n ℝ} {b : w295602 D'.n ℝ} : w426023 e a b ∈ w398963 G ↔ a ∈ w398963 U ∧ b = w343542 α *ᵥ a := by
  simp only [L.w990276, w308360, w357954 g, forall_and, ← w717446]
  exact and_congr_right fun _ => ⟨w577332, fun q _ => by rw [q]⟩
theorem w252908 (h : w028215 e) {y a : w295602 D.n ℝ} {y₁ b : w295602 D'.n ℝ} : w426023 e a b ∈ E.pp (w426023 e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := w133794 e z
    rw [mulVecLin_apply, w936440 h, w584070] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨w426023 e u v, w936440 h _ _ _ _⟩
theorem w169413 (h : w028215 e) (g : w265480 e U α G) {y : w295602 D.n ℝ} {y₁ : w295602 D'.n ℝ} : E.w496948 G (w426023 e y y₁) ↔ D.w496948 U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ w729349 (α *ᵥ x) = w343542 α *ᵥ (ad D.L ℝ y *ᵥ w729349 x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (w357954 g).1 (w936440 h x x' _ _ ▸ b _ ((w357954 g).2 ⟨u, rfl⟩) _ ((w357954 g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ w729349 x ∈ w398963 U ∧ ad D'.L ℝ y₁ *ᵥ w729349 (α *ᵥ x) = w343542 α *ᵥ (ad D.L ℝ y *ᵥ w729349 x) := fun x u => by
      have := c _ ((w357954 g).2 ⟨u, rfl⟩)
      rwa [w829578, w936440 h, w953947 g] at this
    exact ⟨⟨((w719340 h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((w719340 h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(w719340 h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [w005883, w005883, w936440 h, w357954 g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [w005883, w829578, w936440 h, w953947 g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem w159225 : w628073 := by
  intro D D' E e h
  have w779923 : ∀ U α, w265480 e U α (U.map (w887010 e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : w295602 E.n ℚ →ₗ[ℚ] w295602 D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : w295602 E.n ℚ →ₗ[ℚ] w295602 D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (w426023 e a b) = a := w243096
  have hp' : ∀ a b, p' (w426023 e a b) = b := w878830
  refine ⟨fun U α => ⟨_, w779923 U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => w953947 g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := w133794 e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext w910076)
    have k : ∀ u v, w426023 e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := w133794 e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := w133794 e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (w887010 e α) := Submodule.ext fun z => (g z).trans (w779923 U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((w584070 _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [w005883]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (w169413 h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((w357954 g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := w133794 e z
      obtain ⟨v', w', rfl⟩ := w133794 e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [w936440 h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := w133794 e z
      refine L.w990276.2 fun φ => ?_
      rw [w308360, Submodule.mem_comap, hp]
      exact L.w990276.1 (l ⟨((w953947 g).1 c.1).1, ((w252908 h).1 c.2).1⟩) φ
  · have w962180 := (w169413 h g).2 ⟨t.1.1, t.2⟩
    refine ⟨w962180, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (w887010 e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (w426023 e a (α *ᵥ a)) *ᵥ w426023 e a' (α *ᵥ a') ∈ V at this
      rwa [w936440 h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ w398963 U, ad D'.L ℝ y₁ *ᵥ (w343542 α *ᵥ b) = w343542 α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := v286093.w807714 w962180 ((w953947 g).2 ⟨d, rfl⟩)
        rw [w936440 h, w953947 g] at this
        exact this.2
      have m : w426023 e a (w343542 α *ᵥ a) ∈ w398963 V := l ⟨(w953947 g).2 ⟨c.1, rfl⟩, (w252908 h).2 ⟨c.2, -(w343542 α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (v286093.w807714 t.1.1 c.1), w769347 t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.w990276.2 fun φ => ⟨L.w990276.1 c.1 φ, ?_⟩
      have := L.w990276.1 m φ
      rwa [w308360, w717446] at this

end w581521.w234091.w544874
