import P.M17392
import P.M45664
import P.M18517

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.E.w344946 w810138.w250134
open Top (w042895 w488272)
variable {D D' D'' : w063846} {U V W Z : w508236 D.n} {x y : w295602 D.n ℝ} {N N' : ℕ} {t : w295602 D.n ℤ}

theorem w405995 {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem w853263 (a : w295602 D.n ℤ) : w684624 (N • a) = (N : ℚ) • w684624 a := funext fun i => by simp [w684624]
theorem v481606 (h : D.v699124 U N) (p : 0 < N') : D.v699124 U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, w853263 b ▸ U.smul_mem _ u.1, fun x v => by
    rw [w853263, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem w791464 (h : D.v699124 U N) (h' : D.v699124 V N) (d : D.w107538 U = U) (c : V ≤ D.w481399 U) : D.v699124 (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, w747348, w583709⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ w825663 D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((v286093.w330584 u v).symm.trans
    (w763171.w933704 d _ (w663332 p) _ (w663332 (c q))))
  have e : w684624 (b + b') = w684624 b + w684624 b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup w747348 c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := w198395 (L := D.L) u (w684624 b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at w583709 c2 ⊢
  linarith [w583709 u p, c2 v q, o _ w747348 v q, o u p _ c1]⟩
theorem w498837 {ω : w427199 D.n ℚ} (h : ω ∈ v325187 D.L ℚ) {a z : w295602 D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← w327887.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem w738859 (h : U ≤ D.w481399 V) : v657442 D U ≤ D.w481399 V := w225901.2 fun _ u _ v => w860166.2 fun b w => w498837 u (w860166.1 (h v) b w)
theorem w140811 : D.w481399 (v657442 D U) = D.w481399 U := le_antisymm (w153599 (w510716.trans (w153599 le_rfl))) (w153599 (w738859 (w153599 le_rfl)))
theorem w645775 : w568142 D U ⊥ = D.w481399 U := rfl
theorem w003321 (f : w042895 D W) (o : D.w496948 W x) (o' : D.w496948 Z x) {A : Set (w295602 D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ v657442 D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ v325187 D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => w498837 u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := w582146 _ (fun _ => v286093.w458269 (w345817 (w733777 o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((w225901 (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (v286093.w458269 (w763171.w013440 o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (w825663 D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := w327887.2 u
  obtain ⟨r, r1, r2⟩ := w582146 W (fun _ => v286093.w458269 o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := v286093.w458269 (w733777 o' o) ⟨(z r).2 fun a m => v286093.w458269 o (o.2.1 a (l m) r r1) fun d n => by
    rw [w519622, ← r2 _ (o.2.1 a (l m) d n), ← w519622, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, w650234 u, v2 _ (w910639 u d (w510716 n))]
  exact (toBilin'_apply' _ _ _).trans ((w650234 u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem w530922 (d : D.w107538 U = U) (l : U ≤ D.v804134 y) (hy : y ∈ D.X) (o : D.w496948 (D.w481399 U) x) (w : x - y ∈ w398963 (D.w481399 U))
    (p : w234091.w290982 D (D.w481399 U) t x) (g : ∀ a ∈ w525304 D U t, ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.v804134 x := by
  have m := w958473 o.1
  have n := fun a u => w215466.1 (w731507 (w072501 o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ w525304 D U t, u - c ∈ D.v804134 x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (w731507 (V := D.v804134 x ⊔ D.w481399 U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [w512220, add_mulVec, mulVec_add, mulVec_add, w605519 a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ w384980.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (w605519 _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := w860166.1 p.1 _ v
    rwa [w512220, add_mulVec, w860166.1 ((w566471.w154488 o.1).2 (w006108.v505063 p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', w915672, w905775⟩ := k u' v'
  have := m.2.1 _ c2 _ w905775
  rwa [w550753, sub_mulVec, mulVec_sub, mulVec_sub, w860166.1 w915672.1 u v, w605519 c u', w860166.1 c1.1 u' v', g c c1 c' w915672.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem w941395 (h : x ∈ D.X) {X : ℕ} (s : w591806 W X) (k : ∀ a ∈ W, w776185 D x a) : ∃ t : w295602 D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    w684624 t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ w684624 t = 0 → ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, w747348, w583709, w462446⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = w684624 a ∧ ∀ i, |a i| ≤ X}
  haveI := w462446.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (w583709.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (w747348 v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, w684624])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (w462446.fintype_card_le_finrank.trans_eq (by simp))
theorem w426479 (w222901 : w112019) (w924829 : F.w311857) (w485162 : F.w814132) (w942729 : w481345) (p0 : w453409) (t1 : v999912) (D : w063846) (P : w473129 D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.v035323 P c y → y ∈ w398963 W → w042895 D W → U ≤ W → w767836 D U y → (∃ N ≤ B, D.v699124 (v657442 D U) N) →
      (∃ N ≤ B, D.v699124 W N) → ∃ t x, x ∈ D.v460018 (D.w481399 U) y ∧ x ∈ w398963 W ∧ w997872 D x U t (B ^ k) ∧ |w234091.v027078 D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := w006108.w120055 w222901 P hc
  obtain ⟨a, w942729⟩ := w942729 D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := w566471.w837111 D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, w591806 A X → w591806 V X → w591806 (D.w481399 A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((w942729 _ _ (w475849.mono
    ((w942729 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (w475849.mono h' le_add_self)).1
  obtain ⟨c₁, w747348⟩ : w497977 fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, w583709⟩ : w497977 fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, w462446⟩ : w497977 fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, w810668⟩ : w497977 fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, w570428⟩ ⟨N', w074350, w809400⟩ => ?_⟩
  have w802905 := w115923 (U := W) ⟨r.1, f.1, m⟩
  have w538570 := (w924829 D U y ex.1.1).2.2.2.1
  have w179563 := w733777 w538570 w802905
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have w624511 : w591806 (D.w481399 U ⊓ W) (B ^ c₁) := w475849.mono (w140811 (U := U) ▸ s2 (w475849.mono (hC _ y N r (w345817 ex.1.1) w570428).1 (sq n1))
    (w475849.mono (hC _ y N' r w802905 w809400).1 (sq w074350))) (w747348 B b)
  obtain ⟨M, m1, w066881⟩ := (w942729 _ _ w624511).1 y w179563
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r w179563 w066881
  obtain ⟨x, x1, w838305⟩ := t1 D t₀ _ y M v p0 w179563 v1
  have w886459 : w591806 (.span ℚ {w684624 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (w566471.w547074 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (w583709 B b)))⟩)
  have h1 : ∀ a ∈ D.w481399 (.span ℚ {w684624 (v *ᵥ t₀)}) ⊓ (D.w481399 U ⊓ W), w776185 D x a := fun a u => w838305.2 a u.2 (w566471.w684541.1 u.1)
  obtain ⟨t, g1, g2, w731638⟩ := w941395 x1.1 (s2 w886459 (w475849.mono w624511 (le_add_self.trans (w583709 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (w462446 B b))
  have w862646 : x ∈ D.v460018 (D.w481399 U) y := ⟨x1.1, (w442435.le x1.2).1⟩
  have w023185 : x ∈ w398963 W := sub_add_cancel x y ▸ add_mem (w442435.le x1.2).2 m
  have w330657 := w763171.w745107 (h1 _ g2)
  have al : ∀ {a b : w295602 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (w605519 _ _).trans (neg_eq_zero.2 h)
  have w969539 : w525304 D U t ≤ D.w481399 (LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) := (w003321 f (w115923 ⟨x1.1, f.1, w023185⟩)
    (w733777 (w021238 w538570 w862646) (w115923 ⟨x1.1, w763171.w922955 _, w330657⟩)) (A := insert (w684624 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, w860166.1 u.1⟩, fun k => ⟨w860166.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (w738859 fun a u => w860166.2 fun d w => al
        (w731638 a ⟨w566471.w684541.2 (al (w731638 _ ⟨w566471.w684541.2 (w567354 _), w838305.1⟩ (al (w566471.w684541.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have w120277 : w234091.w290982 D (D.w481399 U) t x := ⟨g2.2.1, fun a u w => w796401.1 (w663332 (w969539 ⟨u, al w⟩)) x w330657⟩
  have w393090 : ∀ a ∈ w525304 D U t, ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (w860166.1 (w969539 u) d w)
  have w002667 := (w412739 w862646).w336717 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at w002667
  have w817409 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at w817409
  exact ⟨t, x, w862646, w023185, ⟨⟨w002667 (w530922 ((w485162 D U y).2 ex.1).2.1 ex.2.1 r.1 (w021238 w538570 w862646) w862646.2 w120277 w393090), N, n1.trans
    (le_add_self.trans (w810668 B b)), w570428⟩, w120277, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (w810668 B b))),
    w393090⟩, w817409.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (w810668 B b)))⟩
theorem w110854 {α : w271790 D D'} {β : w271790 D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show w343542 (β * α) *ᵥ y ∈ D''.X by rw [w932100, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem w002485 (γ : w473129 D.n) (a : w295602 D.n ℚ) : w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (w619373 γ).2).trans (one_mulVec a))
theorem w973575 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) (s : w488272 D W) (o : D.Sub (W.map (w430843 γ).mulVecLin)) :
    w488272 D (W.map (w430843 γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (w430843 γ).mulVecLin (Function.LeftInverse.injective (g := (w430843 γ⁻¹).mulVec) (w002485 γ))
      W).finrank_eq ▸ s.2⟩
  rw [← w002485 γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨w656176 ℚ γ * ω * w656176 ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← w002485 γ⁻¹ z, inv_inv, show ad D.L ℚ (w430843 γ *ᵥ _) = _ from w490301 h _]
    have := u (w430843 γ⁻¹ *ᵥ z)
    have e := (w619373 (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) w656176 ℚ γ * (ω * e * A - A * e * ω + this) * w656176 ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (w430843 γ *ᵥ ω *ᵥ ·) (w002485 γ a).symm
theorem w916077 {C : D.v410370} {k η} {γ : w473129 D.n} (g : γ ∈ D.w499190 3) (u : y ∈ D.X) (v : v089970 γ y ∈ D.X) (h : C.v489348 k y η) :
    C.v489348 k (v089970 γ y) η := by
  obtain ⟨r, w575353, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 w575353, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ w575353]; exact h i⟩

end w581521.w209888.R
