import P.M43593
import P.M34072
import P.M25189

set_option autoImplicit false
noncomputable section
namespace w581521.Top.w908312
open Matrix w581521.L w581521.w063846 w581521.w406886 w581521.w234091 w581521.w234091.w475849
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem w822580 (w293067 : w883958) (w222901 : w112019) (lv : F.w249175) (w599009 : F.w997614) (E : w063846) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : w508236 E.n) X,
    (∀ U ∈ [A, B, G, H], E.w496948 U y ∧ ∃ N ≤ X + N₀, E.v699124 U N) → E.w496948 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.v699124 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := w293067 E
  obtain ⟨a, ha⟩ := w942729 E
  choose C1 h1 using fun P : w473129 E.n => w006108.w120055 w222901 P hc
  obtain ⟨k, hk⟩ := v024928 (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], w591806 (U.map (w430843 γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (v286093.v159054 lv w599009 g o).1 (v286093.w497516 g d)).1 (by gcongr)
  have w136914 : ∀ x, (w430843 γ⁻¹).mulVecLin ((w430843 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (w619373 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (v479243 (v479243 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective w136914)] at s'
  obtain ⟨N, nb, w807418⟩ := (ha _ _ s').1 _ (v286093.v159054 lv w599009 g o).1
  have := v286093.w497516 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 w807418
  rw [← Submodule.map_comp, show (w430843 γ⁻¹).mulVecLin ∘ₗ (w430843 γ).mulVecLin = LinearMap.id from LinearMap.ext w136914,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : w063846} {U : w508236 D.n} {V : w508236 D'.n} {y : w295602 D.n ℝ} {y' : w295602 D'.n ℝ} {W : Submodule ℚ (w295602 D.n ℚ × w295602 D'.n ℚ)} {N : ℕ}
theorem w842896 : D.w496948 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [w496948, w990276, w194913]
def v424999 (W : Submodule ℚ (w295602 D.n ℚ × w295602 D'.n ℚ)) : w508236 (w184345 D D').n := W.map (w900012 ℚ)
theorem w253639 : Function.Injective (w900012 ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((w584070 _ _ _ _).1 e)
theorem w131685 (W' : Submodule ℚ (w295602 D.n ℚ × w295602 D'.n ℚ)) : v424999 W ⊔ v424999 W' = v424999 (W ⊔ W') := (Submodule.map_sup W W' (w900012 ℚ)).symm
theorem w980127 (W' : Submodule ℚ (w295602 D.n ℚ × w295602 D'.n ℚ)) : v424999 W ⊓ v424999 W' = v424999 (W ⊓ W') := (Submodule.map_inf (w900012 ℚ) w253639).symm
theorem w468080 (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (w184345 D D').w496948 (v424999 W) (w426023 y y') := by
  have e : ∀ a b (q : w295602 D.n ℚ × w295602 D'.n ℚ), w900012 ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (w066048 D.L D'.L) ℚ (w426023 a b) *ᵥ w426023 q.1 q.2 := fun a b q => by rw [w091808, w150287]; rfl
  refine w842896.2 ⟨(w719340 y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (w066048 D.L D'.L) ℚ u *ᵥ w426023 q.1 q.2) (w626122 y y' φ).symm)⟩
theorem w770560 (h : D.w496948 U y) (h' : D'.w496948 V y') : (w184345 D D').w496948 (v424999 (U.prod V)) (w426023 y y') :=
  w468080 h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(w842896.1 h).2.2 _ a.1 φ, (w842896.1 h').2.2 _ a.2 φ⟩
theorem w939346 (a : w295602 D.n ℤ) (a' : w295602 D'.n ℤ) : w684624 (w426023 a a') = w426023 (w684624 a) (w684624 a') := w626122 a a' Int.cast
theorem w287668 (a b : w295602 D.n ℤ) (a' b' : w295602 D'.n ℤ) (x x') :
    ((N : ℚ) • w684624 (w426023 a a') - w684624 (w426023 b b')) ⬝ᵥ w825663 (w066048 D.L D'.L) ℚ *ᵥ w426023 x x' =
      ((N : ℚ) • w684624 a - w684624 b) ⬝ᵥ w825663 D.L ℚ *ᵥ x + ((N : ℚ) • w684624 a' - w684624 b') ⬝ᵥ w825663 D'.L ℚ *ᵥ x' := by
  simp only [w939346, w773595, w150287, sub_dotProduct, smul_dotProduct, w760793, smul_eq_mul]
  ring
theorem w309456 (h : (w184345 D D').v699124 (v424999 (U.prod V)) N) : D.v699124 U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (w426023 a 0)
  obtain ⟨b, b', rfl⟩ := w133794 (n := D.n) (n' := D'.n) b
  refine ⟨b, ((w584070 _ _ _ _).1 (e.trans (w939346 b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (w287668 a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem w312644 (h : D'.v699124 V N) : (w184345 D D').v699124 (v424999 ((⊥ : w508236 D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := w133794 (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨w426023 0 b, ⟨(w684624 0, w684624 b), ⟨funext fun _ => Int.cast_zero, m⟩, (w939346 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (w287668 a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem w727087 : D.Sub (D.w481399 U) := fun a ha b hb => w860166.2 fun x hx => by
  rw [v511422, w860166.1 ha x hx, w860166.1 hb x hx, w611040, zero_mulVec, mulVec_zero, add_zero]
theorem w609441 (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ w729349 x = 0) : y ∈ w398963 (D.w481399 U) := w990276.2 fun φ => w860166.2 fun x hx => by
  rw [w605519, ← w194913, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem w641078 (w293067 : w883958) (w222901 : w112019) (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) : w906669 := fun D D' α z w384715 => by
  have w059037 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, w384715.lie, mulVec_mulVec]
  have w407476 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.v804134 z := w990276.1 (w791294.2 fun _ => And.right)
  have w085426 : ∀ t ∈ D'.v804134 z, ∀ t' ∈ D'.v804134 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    w384715.w481399.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.v804134 z ≤ D'.w481399 (LinearMap.range α.mulVecLin) := sInf_le ⟨w727087, w609441 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← w506176, mulVec_mulVec, w384715.w481399.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.v804134 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => w860166.1 (l a) _ ⟨x, rfl⟩
  generalize D'.v804134 z = T at w407476 w085426 cm
  have w583709 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, cm x t' b, w085426 t a t' b, w605519 t, cm x' t a, w059037, neg_zero, add_zero,
      add_zero, add_zero]
  have w353116 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (w343542 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← w717446]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have w752815 : ∀ y ∈ D.X, D.w668408 (D.w481399 K) y := fun y h => ⟨h, w727087, w609441 fun x hx => w384715.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (w184345 D D').w496948 (v424999 α.mulVecLin.graph) (w426023 y (w343542 α *ᵥ y + z)) ∧
      (w184345 D D').w496948 (v424999 ((⊥ : w508236 D.n).prod T)) (w426023 y (w343542 α *ᵥ y + z)) ∧
      (w184345 D D').w496948 (v424999 ((D.w481399 K).prod (⊥ : w508236 D'.n))) (w426023 y (w343542 α *ᵥ y + z)) := fun y h => by
    have h' := w384715.mem y h
    refine ⟨w468080 h h' (fun p a q b => ?_) fun q b φ => ?_, w770560 (v286093.w536226 h) (w842896.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), w770560 (w115923 (w752815 y h)) (v286093.w536226 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (w059037 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, w353116]; simpa only [add_zero, mulVecLin_apply] using w583709 (φ ∘ y) q.1 _ (w407476 φ) 0 T.zero_mem
    · rw [w085426 t a t' b]; exact zero_mem _
    · rw [w353116, w512220, add_mulVec, cm _ t a, w085426 _ (w407476 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, w570428, w074350⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨w966260, d1⟩ := (w924829 _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (w924829 _ _ _ w570428).1
  obtain ⟨w447294, d3⟩ := (w924829 _ _ _ w074350).1
  obtain ⟨k, hk⟩ := w822580 w293067 w222901 lv w599009 (w184345 D D') (w966260 + N2 + w447294)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, w570428, w074350⟩ := no y h
  let U := D.w481399 K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact w583709 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have w119547 : D.w668408 U y := ⟨h, fun x hx x' hx' => ⟨w727087 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    w990276.2 fun φ => ⟨w990276.1 (w752815 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (w353116 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (w990276.1 a1.2.2 φ)) (Submodule.mem_sup_right (w407476 φ))⟩⟩
  have e : (v424999 α.mulVecLin.graph ⊔ v424999 ((⊥ : w508236 D.n).prod V) ⊔ v424999 ((⊥ : w508236 D.n).prod T)) ⊓ v424999 ((D.w481399 K).prod ⊥) =
      v424999 (U.prod ⊥) := by
    rw [w131685, w131685, w980127]
    refine congrArg v424999 (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := w770560 (w115923 w119547) (v286093.w536226 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, w807418⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, w966260, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨w770560 (v286093.w536226 h) (w115923 a1), N', by omega, w312644 d⟩, List.forall_mem_cons.2 ⟨⟨w570428, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨w074350, w447294, by omega, d3⟩⟩⟩⟩) o
  rw [e] at w807418
  refine ⟨N, ⟨U, w119547, fun x hx x' hx' => ?_, w309456 w807418⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.v804134 (w343542 α *ᵥ y + z) ≤ (D.v804134 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (w958473 h).2.1 m hm m' hm', (w583709 m m' t ht t' ht').symm⟩,
    w990276.2 fun φ => w353116 φ y ▸ Submodule.add_mem_sup ⟨_, w990276.1 (w958473 h).2.2 φ, rfl⟩ (w407476 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (w727087 x hx.1 x' hx'.1) ((sInf_le (w752815 y h).2 : D.v804134 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine v286093.w458269 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => w889875⟩ trivial fun v _ => ?_
  rw [w891079]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w605519 w, neg_eq_zero]
  refine w860166.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [w059037, w605519 w, mulVec_neg, w059037, f, cm _ t ht, neg_zero, mulVec_zero]

end w581521.Top.w908312
