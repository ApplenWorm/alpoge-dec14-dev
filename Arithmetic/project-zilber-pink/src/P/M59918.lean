import P.M98873

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

variable {D : w063846} {u u' : ℕ → w427199 D.n ℤ} {y : w295602 D.n ℝ}

theorem w231971 {U : w508236 D.n} {r : w295602 D.n ℚ} (o : ∀ a ∈ U, v027078 D r a = 0) {w : w295602 D.n ℝ} (hw : w ∈ w398963 U) :
    v027078 D (w729349 r) w = 0 := by
  have z := v286093.w211200 (Matrix.toLinearMap₂' ℝ (w825663 D.L ℝ) (w729349 r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', v286093.w330584, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem w088828 (m0 : v132643) (w265582 : w692049) (hk : w678707) (el : w538196) : w424230 := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, w560602⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, w583709, w462446, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (w265582 D u u' w).2.2.1 a _ (w560602 ▸ (w265582 D u u' w).2.2.2 α β Q w583709)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : w343542 (β - 1) = w343542 β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [w776185, w605519, w691207, ← c2, mul_comm, map_mul, w932100, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← w462446, sub_self, mulVec_zero, neg_zero]

theorem w145410 : w465279 := by
  intro w207706 m0 w265582 sp pc w088828 D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (w964141 C) σ y y u m).1
  obtain ⟨hy, -, w991243, -⟩ := C.wf _ _ _ _ m
  have l1 := (w265582 D u u' w).1
  let c : w295602 D.n ℤ →+ w295602 D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.w481399 (D.v804134 y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, w528174 u (w684624 a.1) (w684624 b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := w088828 D (w964141 C) σ y y u _ (pc D D C C) m ((w154488 hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (w154488 hy).2 h1⟩, h2, h3⟩
  have key := w207706 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -v027078 D a.1 b.1) fun b b' => by
      rw [← neg_add, v027078, v027078, v027078, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -v027078 D (a.1 + a'.1) b.1 = -v027078 D a.1 b.1 + -v027078 D a'.1 b.1 by rw [v027078, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (w198395 (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (w729349 (w684624 a.1)) ((w154488 hy).1 a.2) (by
        rw [v027078, v286093.w330584, show _ ⬝ᵥ _ = _ from w272053 a.1 a.1]; exact_mod_cast e)
      simpa [w729349, w684624] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [w272053, w272053] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (w991243 i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.w481399 (D.v804134 y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (w154488 hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : w508236 D.n} (h : D.w496948 U y) (a : w295602 D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, v027078 D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (w825663 D.L ℚ)).orthogonal U → ∀ x ∈ U, v027078 D z x = 0 := fun z hz x hx =>
    (w198395 z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (w825663 D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', w198395, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => v286093.w458269 h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem w183834 : D.w107538 (D.v804134 y) = ⊥ ↔ D.v804134 y ≤ D.w481399 (D.v804134 y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => w860166.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ w860166.1 (h ha) x hx⟩
theorem w153599 {U : w508236 D.n} : U ≤ D.w481399 (D.w481399 U) := fun a ha => w860166.2 fun x hx => by
  rw [w605519, w860166.1 hx a ha, neg_zero]

theorem w346786 : w280799 := by
  intro m0 k w265582 sp pc w088828 rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (w964141 C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := w987861 w
  rw [w183834] at cm
  have h1 : ∀ a ∈ D.w481399 (D.v804134 y), ∃ a' ∈ D.w481399 (D.v804134 y'), w528174 u a a' := fun a h =>
    (w088828 D (w964141 C) σ y y' u a (pc D D C C) m ((w154488 hy).1 h)).imp fun _ e => ⟨(w154488 hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.w481399 (D.v804134 y'), ∃ a' ∈ D.w481399 (D.v804134 y), w528174 u' a a' := fun a h =>
    (w088828 D (w964141 C) _ y' y u' a (pc D D C C) m' ((w154488 hy').1 h)).imp fun _ e => ⟨(w154488 hy).2 e.1, e.2⟩
  have c1 := (w265582 D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((w265582 D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.w481399 (D.w481399 (D.v804134 y)) ≤ D.w481399 (D.v804134 y) from fun z hz => w860166.2 fun x hx =>
    w860166.1 hz x (cm hx))] at r2
  have w738687 := w153599.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', w183834.2 w738687⟩, (w265582 D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (w115923 (w958473 hy')) a'
  have w747348 := sub_mem a1 (w738687 s1)
  obtain ⟨b, w583709, w462446⟩ := h2 _ w747348
  replace w462446 := ((w265582 D u' u w').1 _ _ w462446).1
  have e1 := rc D C σ y y' u _ _ m ((w154488 hy).1 w583709) w462446
  rw [show v027078 D y' (w729349 (a' - s)) = 0 from (w198395 _ _).trans (w231971 s2 (w958473 hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.v804134 y ≤ D.v804134 y ⊓ LinearMap.ker (toBilin' (w825663 D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [w860166.1 (cm hz.1) x hx.1]; exact zero_mem _, w442435.ge ⟨(w958473 hy).2.2, w990276.2 fun φ => by
      have := congrArg φ ((w198395 _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, w729349, w825663, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : v027078 D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((w265582 D u u' w).1 _ _ w462446).2.2.1 _ _ a2).2.2.1] at e2
  have w694113 := ((sp D).2 y' hy').2.1 _ ((w154488 hy').1 w747348) (by
    rw [v027078, v286093.w330584, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun w694113 i))
  exact ⟨_, s1, a2⟩

end w581521.w234091.w566471
