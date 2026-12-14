import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

namespace w705606

private noncomputable def w305271 (P : w877358 k F) (n : ℤ) (α : w877358 k F → F) : k :=
  P.val (P.v901826 ^ n * α P)

private noncomputable def w384607 (P : w877358 k F) (n : ℤ) : w877358 k F → F :=
  fun Q => if Q = P then P.v901826 ^ n else 0

private theorem w695454 (hM : w458836) (hA : w290944) (hC : w620385) {E : v211053 k F}
    {α : w877358 k F → F} : α ∈ w119155 E ↔ ∀ P : w877358 k F, P.v494659 (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.w919951 _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.w058150 hM (P.w133803 hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem w010878 {D E : v211053 k F} (h : D ≤ E) : w119155 D ≤ w119155 E :=
  Submodule.span_mono fun _ hα P => P.w826404 (neg_le_neg (h P)) (hα P)

omit [w030724 k F] in
private theorem w229919 {g : w877358 k F → F} : g ∈ v930599 k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem w115947 (hI : w312677) (hM : w458836) (hA : w290944) (hC : w620385)
    {E : v211053 k F} {f : F} : f ∈ w169090 k E ↔ (fun _ : w877358 k F => f) ∈ w119155 E := by
  rw [hI k F, w695454 hM hA hC]

private theorem w053369 (hM : w458836) (hP : w478370) (P : w877358 k F)
    {m n : ℤ} {x : F} : P.v494659 m (P.v901826 ^ n * x) ↔ P.v494659 (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, w877358.v494659]
  have ht := P.w211839 hP
  have w713276 : P.v901826 ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.w428718 w713276, P.w428718 hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.w674486 hM ht,
    P.w768506 hP]
  omega

private theorem w574530 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825)
    (P : w877358 k F) {x y : F} (hx : P.v494659 0 x) (hy : P.v494659 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.v994837 hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.w305260 hM hA (P.w086193 hV hx) ?_
  simpa using P.w058150 hM (P.w133803 hC c) (P.w086193 hV hy)

private theorem v089108 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825)
    (P : w877358 k F) {y : F} (hy : P.v494659 0 y) : P.val y = 0 ↔ P.v494659 1 y := by
  constructor
  · intro h
    simpa [h] using P.w086193 hV hy
  · intro h
    exact P.v994837 hM hA hC hV (by simpa using h)

private theorem w291471 (hM : w458836) (hA : w290944) (hC : w620385) (hP : w478370)
    (hV : w424825) {E : v211053 k F} (P : w877358 k F) {a b : w877358 k F → F} (ha : a ∈ w119155 E)
    (hb : b ∈ w119155 E) (c : k) :
    w305271 P (E P) (a - c • b) = w305271 P (E P) a - c * w305271 P (E P) b := by
  rw [w695454 hM hA hC] at ha hb
  have h0 : ∀ β : w877358 k F → F, (∀ Q : w877358 k F, Q.v494659 (-(E Q)) (β Q)) →
      P.v494659 0 (P.v901826 ^ (E P) * β P) := fun β hβ => by
    rw [w053369 hM hP]
    simpa using hβ P
  unfold w305271
  have h : P.v901826 ^ (E P) * (a - c • b) P =
      P.v901826 ^ (E P) * a P - algebraMap k F c * (P.v901826 ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, w574530 hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem w035420 (hM : w458836) (hA : w290944) (hC : w620385)
    (hP : w478370) (hV : w424825) {A C : v211053 k F} {P : w877358 k F} (w095606 : C P = A P + 1)
    (w103354 : ∀ Q : w877358 k F, Q ≠ P → C Q = A Q) {α : w877358 k F → F} (hα : α ∈ w119155 C) :
    α ∈ w119155 A ↔ w305271 P (C P) α = 0 := by
  rw [w695454 hM hA hC] at hα ⊢
  have h0 : P.v494659 0 (P.v901826 ^ (C P) * α P) := by
    rw [w053369 hM hP]
    simpa using hα P
  unfold w305271
  rw [v089108 hM hA hC hV P h0, w053369 hM hP, w095606,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← w103354 Q hQ]
      exact hα Q

private theorem w893031 (w908336 : w246001) (hSt : w377650) (hI : w312677) (hM : w458836)
    (hA : w290944) (hC : w620385) (hP : w478370) (hV : w424825) (A C : v211053 k F)
    (P : w877358 k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (w377109 k A)) :
    FiniteDimensional k (w377109 k C) ∧ (w249839 k A : ℤ) - w249839 k C =
      1 - ((Module.finrank k (w169090 k C) : ℤ) - Module.finrank k (w169090 k A)) := by
  have w095606 : C P = A P + 1 := by simp [hCs]
  have w103354 : ∀ Q : w877358 k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, w095606]
      omega
    · rw [w103354 Q hQ]
  have w795580 : (C - A).v957260 = 1 := by
    simp [hCs, v211053.v957260]
  have w424931 := hSt k F A C hAC
  rw [w795580] at w424931
  have := w908336 k F A
  have := w908336 k F C
  have w257914 : w169090 k A ≤ w169090 k C := w916034 hI hAC
  have hmono := Submodule.finrank_mono w257914
  have hsup : w119155 A ⊔ v930599 k F ≤ w119155 C ⊔ v930599 k F := sup_le_sup_right (w010878 hAC) _
  unfold w249839
  by_cases w869464 : w169090 k C ≤ w169090 k A
  ·
    have w102878 : w169090 k C = w169090 k A := le_antisymm w869464 w257914
    have heC : w384607 P (-(C P)) ∈ w119155 C := by
      rw [w695454 hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [w384607, ↓reduceIte]
        refine Or.inr ?_
        rw [P.w674486 hM (P.w211839 hP), P.w768506 hP, mul_one]
      · simp only [w384607, hQ, ↓reduceIte]
        exact Q.w919951 _
    have w131025 : w305271 P (C P) (w384607 P (-(C P))) = 1 := by
      simp only [w305271, w384607, ↓reduceIte]
      rw [← zpow_add₀ (P.w211839 hP), add_neg_cancel, zpow_zero]
      simpa using P.w154774 hM hA hC hV (1 : k)
    have w078331 : w384607 P (-(C P)) ∈ w165370 k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra w713276
      apply hQ
      simp only [w384607, w713276, ↓reduceIte]
      exact Q.w919951 0
    set w718370 := Submodule.comap (w165370 k F).subtype (w119155 A ⊔ v930599 k F) with hSA
    set w250134 := Submodule.comap (w165370 k F).subtype (w119155 C ⊔ v930599 k F) with hSC
    have hS : w718370 ≤ w250134 := Submodule.comap_mono hsup
    let e : w165370 k F := ⟨w384607 P (-(C P)), w078331⟩
    have w304030 : e ∈ w250134 := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have w007485 : e ∉ w718370 := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, w535100⟩ := h
      obtain ⟨f, rfl⟩ := w229919.mp hg
      have w873436 : w384607 P (-(C P)) = a + fun _ => f := w535100.symm
      have hfC : (fun _ : w877358 k F => f) ∈ w119155 C := by
        have h' : (fun _ : w877358 k F => f) = w384607 P (-(C P)) - a := by
          rw [w873436]
          abel
        rw [h']
        exact sub_mem heC (w010878 hAC ha)
      have hfA : (fun _ : w877358 k F => f) ∈ w119155 A :=
        (w115947 hI hM hA hC).mp (w869464 ((w115947 hI hM hA hC).mpr hfC))
      have w703266 : w384607 P (-(C P)) ∈ w119155 A := by
        rw [w873436]
        exact add_mem ha hfA
      have h0 := (w035420 hM hA hC hP hV w095606 w103354 heC).mp w703266
      rw [w131025] at h0
      exact one_ne_zero h0
    have hK : w250134.map w718370.mkQ = k ∙ w718370.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, w535100⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨w305271 P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - w305271 P (C P) a • w384607 P (-(C P)), ?_, g, hg, ?_⟩
        · rw [w035420 hM hA hC hP hV w095606 w103354 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            w291471 hM hA hC hP hV P ha heC, w131025, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : w877358 k F → F) = a + g from w535100.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, w304030, rfl⟩
    have w713276 : w718370.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact w007485
    have hK1 : Module.finrank k (w250134.map w718370.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton w713276
    let eqv := Submodule.quotientQuotientEquivQuotient w718370 w250134 hS
    have : FiniteDimensional k (w377109 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (w250134.map w718370.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [w102878]
    change ((Module.finrank k (w165370 k F ⧸ w718370) : ℕ) : ℤ) - Module.finrank k (w165370 k F ⧸ w250134) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp w869464
    have hlt : Module.finrank k (w169090 k A) < Module.finrank k (w169090 k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne w257914 fun h => hfA (h ▸ hfC))
    have hb := (w115947 hI hM hA hC).mp hfC
    have w203463 : (fun _ : w877358 k F => f) ∉ w119155 A := fun h => hfA ((w115947 hI hM hA hC).mpr h)
    have w316684 : w305271 P (C P) (fun _ : w877358 k F => f) ≠ 0 := fun h =>
      w203463 ((w035420 hM hA hC hP hV w095606 w103354 hb).mpr h)
    have heq : Submodule.comap (w165370 k F).subtype (w119155 A ⊔ v930599 k F) =
        Submodule.comap (w165370 k F).subtype (w119155 C ⊔ v930599 k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, w535100⟩ := hx
      set r := w305271 P (C P) a / w305271 P (C P) (fun _ : w877358 k F => f)
      refine ⟨a - r • (fun _ : w877358 k F => f), ?_, r • (fun _ : w877358 k F => f) + g, ?_, ?_⟩
      · rw [w035420 hM hA hC hP hV w095606 w103354 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          w291471 hM hA hC hP hV P ha hb, div_mul_cancel₀ _ w316684, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (w229919.mpr ⟨f, rfl⟩)) hg
      · rw [← w535100]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (w377109 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (w377109 k A) = Module.finrank k (w377109 k C) := eqv.finrank_eq
    omega

omit [w030724 k F] in
private theorem w642438 (D : v211053 k F) (h0 : 0 ≤ D) (hd : D.v957260 = 0) :
    D = 0 := by
  unfold v211053.v957260 Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem w926160 (w908336 : w246001) (hSt : w377650) (hI : w312677) (hM : w458836)
    (hA : w290944) (hC : w620385) (hP : w478370) (hV : w424825) (n : ℕ) :
    ∀ A B : v211053 k F, A ≤ B → (B - A).v957260 = n → FiniteDimensional k (w377109 k A) →
      FiniteDimensional k (w377109 k B) ∧ (w249839 k A : ℤ) - w249839 k B =
        (B - A).v957260 - ((Module.finrank k (w169090 k B) : ℤ) - Module.finrank k (w169090 k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      w642438 _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [v211053.v957260]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have w713276 : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [v211053.v957260] at hd
      omega
    obtain ⟨P, w407867⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact w713276 (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using w407867
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have w795580 : (B - C).v957260 = n := by
      rw [hCs, sub_add_eq_sub_sub, v211053.w670036, hd]
      simp [v211053.v957260]
    obtain ⟨hfC, h1⟩ := w893031 w908336 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB w795580 hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [w795580] at h2
    push_cast
    omega

end w705606

theorem w865347 : w807335 := by
  intro _ w908336 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).v957260 = ((B - A).v957260.toNat : ℤ) := by
    have : 0 ≤ (B - A).v957260 := by
      unfold v211053.v957260 Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact w705606.w926160 w908336 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end w439130.w902588
