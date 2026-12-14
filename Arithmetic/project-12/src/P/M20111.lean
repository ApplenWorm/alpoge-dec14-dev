module

public import Mathlib
import P.M99453

@[expose] public section

namespace w357961.w694434

variable {A B : Type*}

noncomputable def v248192 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def w464261 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem w952185 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : v248192 c (n + n') = v248192 c n + v248192 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem w092956 (c : A → B →₀ ℤ) (a : A) (k : ℕ) : v248192 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem w052488 (γ : A → ℝ) (n n' : A →₀ ℕ) : w464261 γ (n + n') = w464261 γ n + w464261 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem w511266 (γ : A → ℝ) (a : A) (k : ℕ) : w464261 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def w680301 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := v248192 c
  map_zero' := Finsupp.sum_zero_index
  map_add' := w952185 c

private noncomputable def w501393 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := w464261 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := w052488 γ

private theorem w790021 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, v248192 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, v248192 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, v248192 c n = v := by
  change v ∈ AddMonoidHom.mrange (w680301 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w w573381 hw => exact add_mem w573381 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (w680301 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (w680301 c) from neg b) m

private theorem w468281 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem w910358 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem v133007 {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def w271195 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem w702704 {s t : Set G} (hst : s ⊆ t) : w271195 B s ≤ w271195 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem w931167 {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (w573381 : v ∈ w271195 B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ w573381
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [v133007, w910358]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem w278805 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem w855076 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : v248192 c (move g n) = move g (v248192 c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [v248192]
  | add n n' hn hn' => simp only [map_add, w952185, hn, hn']
  | single a k => rw [w910358, w092956, w092956, map_nsmul, w278805 hc]

omit [MulAction G B] in
private theorem w090587 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    w464261 γ (move g n) = w464261 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, w052488, hn, hn']
  | single a k => rw [w910358, w511266, w511266, hγ]

private theorem w637853 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (w231330 : ∀ n : A →₀ ℕ, v248192 c n = 0 → w464261 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : v248192 c n ∈ w271195 B s) :
    w464261 γ n ≤ 0 := by
  have w895817 : v248192 c (trace H n) = 0 := by
    rw [← w931167 hs hn, v133007, v133007]
    exact (map_sum (w680301 c) _ _).trans (Finset.sum_congr rfl fun h _ => w855076 hc h n)
  have w169087 : w464261 γ (trace H n) = Fintype.card H * w464261 γ n := by
    rw [v133007, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (w501393 γ) _ _).trans (Finset.sum_congr rfl fun h _ => w090587 hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (w169087 ▸ w231330 _ w895817) hcard

omit [MulAction G A] in
private noncomputable def w556574 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), v248192 c n - x.1 ∈ w271195 B (s : Set G) ∧ w464261 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [v248192], by simp [w464261]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [w052488, hn', hm', Prod.snd_add]⟩
    rw [w952185, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (w702704 Set.subset_union_left hn) (w702704 Set.subset_union_right hm)

omit [MulAction G A] in
private theorem w591148 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (v248192 c n, w464261 γ n) ∈ w556574 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem w553431 (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ w556574 G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [v248192]⟩, by simp [w464261]⟩

end Symmetry

theorem w885816 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (w231330 : ∀ n : A →₀ ℕ, v248192 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, v248192 c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, v248192 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have w169087 : w716136 (w556574 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact w637853 hc hγ w231330 Subgroup.subset_closure (by simpa using hn)
  have w264725 : ∀ v, ∃ t, (v, t) ∈ w556574 G c γ := fun v => by
    obtain ⟨n, rfl⟩ := w790021 pos neg v
    exact ⟨_, w591148 c γ n⟩
  obtain ⟨F, hF⟩ := w169087.w872582 w264725
  have w551031 : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (w553431 c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (w551031 g b) ?_⟩
  · rw [← w468281]
    simpa [w092956, w511266] using hF _ _ (w591148 c γ (Finsupp.single a 1))
  · simpa using w551031 g⁻¹ (g • b)

end w357961.w694434
