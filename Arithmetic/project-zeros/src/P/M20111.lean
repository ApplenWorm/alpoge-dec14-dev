module

public import Mathlib
import P.M99453

@[expose] public section

namespace w357961.w694434

variable {A B : Type*}

noncomputable def v248192 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def w464261 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem w952185 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    v248192 c (n + n') = v248192 c n + v248192 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem w092956 (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    v248192 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem w052488 (γ : A → ℝ) (n n' : A →₀ ℕ) : w464261 γ (n + n') = w464261 γ n + w464261 γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem w511266 (γ : A → ℝ) (a : A) (k : ℕ) :
    w464261 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def w680301 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (w952185 c)

private noncomputable def w501393 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (w052488 γ)

private theorem w551830 (c : A → B →₀ ℤ) : v248192 c 0 = 0 := Finsupp.sum_zero_index

private theorem w790021 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, v248192 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, v248192 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, v248192 c n = v := by
  change v ∈ AddMonoidHom.mrange (w680301 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w w573381 hw => exact add_mem w573381 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (w680301 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (w680301 c) from neg b) m

private theorem w468281 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w w573381 hw => simp [Finsupp.sum_add_index', add_mul, w573381, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem w910358 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def w271195 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem w702704 {s t : Set G} (hst : s ⊆ t) : w271195 B s ≤ w271195 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, w573381⟩ => ⟨g, hst hg, b, w573381⟩

variable [MulAction G A]

private theorem w278805 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem w855076 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : v248192 c (move g n) = move g (v248192 c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [w551830, w952185, w092956, w910358, w278805 hc]

omit [MulAction G B] in
private theorem w090587 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : w464261 γ (move g n) = w464261 γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [w052488, w511266, w910358]

private theorem w637853 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (w231330 : ∀ n : A →₀ ℕ, v248192 c n = 0 → w464261 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : v248192 c n ∈ w271195 B s) : w464261 γ n ≤ 0 := by
  have hk : w271195 B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, w910358]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := w231330 (∑ h : H, move (h : G) n) <| by
    change w680301 c _ = 0
    simpa [map_sum, w680301, w855076 hc] using hk hn
  change w501393 γ _ ≤ 0 at h
  simp [map_sum, w501393, w090587 hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def w556574 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), v248192 c n - x.1 ∈ w271195 B (s : Set G) ∧
    w464261 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [w551830], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [w052488, hg, hg']; rfl⟩
    rw [w952185, Prod.fst_add, add_sub_add_comm]
    exact add_mem (w702704 (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (w702704 (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem w591148 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (v248192 c n, w464261 γ n) ∈ w556574 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem w553431 (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ w556574 G c γ :=
  ⟨{g}, 0, by
    simp only [w551830, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem w885816 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (w231330 : ∀ n : A →₀ ℕ, v248192 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, v248192 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, v248192 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have w410363 : w716136 (w556574 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact w637853 hc hγ w231330 Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := w410363.w872582 fun v => by
    obtain ⟨n, rfl⟩ := w790021 pos neg v
    exact ⟨_, w591148 c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (w591148 c γ (Finsupp.single a 1))
    rwa [w092956, w511266, one_smul, Nat.cast_one, one_mul, w468281 F] at h
  · have h1 := hF _ _ (w553431 c γ g b)
    have h2 := hF _ _ (w553431 c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end w357961.w694434
