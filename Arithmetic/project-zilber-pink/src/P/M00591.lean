import Mathlib
import P.M94514
set_option autoImplicit false

noncomputable section
namespace w581521.w380013
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem w300698 (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.w173738 x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem w338516 {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.w173738 x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := w300698 e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem w835954 {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, w338516 e h1, max_eq_right h1.le]
  · rw [w338516 e h1, max_eq_left h1.le]

theorem w127796 {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.w173738 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w341082 (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.w173738 _ _).trans (max_le ih (by simp))

theorem w694292 (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast w341082 e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact w341082 e m

theorem w783649 : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem w472405 : 0 < e.v.ν (p : ℂ) := by
  rw [w783649 e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem w036319 : e.v.ν (p : ℂ) < 1 := by
  rw [w783649 e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem w719514 (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (w341082 e n)
  have h2 := e.v.w173738 ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (w694292 e w)) (w036319 e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (w694292 e u))
  · exact absurd h4 (not_le.2 h3)

theorem w605937 (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.w285451 _

theorem w018403 (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (w605937 e b).1 b.2
  have hc1 := (w605937 e c).1 c.2
  have w055743 := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem w264805 : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem w131703 (hW : w460388) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have w778463 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [w264805 e]; exact e.hϖ
  rw [w778463] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra w713276
    push Not at w713276
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact w713276 n
  have w424931 : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra w713276
    push Not at w713276
    obtain ⟨n, hn⟩ := hex
    have w264725 : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact w713276 n ih
    exact hn (w264725 n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := w424931
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := w018403 e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem w408269 (hW : w460388) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := w131703 e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := w131703 e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem w086057 (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := w036319 e
  have hp0 := w472405 e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem w890220 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (w055743 : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := w408269 e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := w408269 e hW ⟨b, hb⟩ (fun h0 => w055743 (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := w086057 e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have w802658 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have w794563 : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst w794563
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem w298646 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases w630299 : t a = 0
    · rw [w630299, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [w630299, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, w839087⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [w839087, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have w110581 : a ≠ j := fun h => ha (h ▸ hj)
        have w713276 : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [w839087]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) w110581 w630299 hj0
        have hmax := w835954 e w713276
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, w839087]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem w931071 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply w298646 e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti w271128 heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => w271128 (by simp [h0])
  exact hij (hf i hi j hj (w890220 e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem w707002 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have w446629 : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have w000881 : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact w000881⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w w000881) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (w931071 e hW ε hε w w446629 (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (w086057 e ε hε w w446629).1 _))

theorem w267833 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem w128175 (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (w961853 : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have w573381 : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at w961853; exact hp0 w961853.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, w961853, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ w573381]⟩


section
variable {p : ℕ} (e : Loc p)

theorem w832313 (hG : w994896) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.v463352 τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have w795580 : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, w268580, w040810⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← w040810]
  exact h τ hτ w268580

theorem w036900 (hG : w994896) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.v463352 τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := w832313 e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem w568196 (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem w956240 (hW : w460388) (hG : w994896) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.v463352 τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := w707002 e hW ε hε (⊥ : IntermediateField e.K ℂ) (w568196 e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, w268580, w040810⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => w268580 _ (IntermediateField.algebraMap_mem _ a), w040810⟩

theorem w366660 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [w961853]

theorem w136070 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (w366660 e ε hε v0 w961853)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [w707002 e hW ε hε e.K (fun a => a.2) v0 w961853, natDegree_X_pow_sub_C]

theorem w354572 {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem w571476 (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem w906201 (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem w692060 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w275676 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := w931071 e hW ε hε v0 w275676 Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [w354572 e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem w726314 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w275676 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := w692060 e hW ε hε v0 w275676 hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := w408269 e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (w086057 e ε hε v0 w275676).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← w275676, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem w876173 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w275676 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := w726314 e hW ε hε v0 w275676 hx hdim y hy hy0
  obtain ⟨h0, w860464⟩ := w086057 e ε hε v0 w275676
  rw [hk] at h1 ⊢
  have w578897 : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 w860464.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 w860464.le w578897
    _ = e.v.ν v0 := zpow_one _

theorem w435919 (hW : w460388) (τ : ℂ ≃+* ℂ) (hτ : e.v463352 τ) (w855932 : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.w285451 y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, w855932]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := w300698 e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem w588944 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have w247319 : (g v0) ^ ε = p := by rw [← map_pow, w961853, map_natCast]
  obtain ⟨i, -, hi⟩ := w128175 ε hε hζ w961853 (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) w247319
  have w769612 := w267833 e ε hε hεp hζ.pow_eq_one
  have hy' := w354572 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (w571476 e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (w571476 e v0 _ w769612) _) (w906201 e v0)) _)

theorem w494941 {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (w573381 : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := w354572 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, w573381]

theorem w197153 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (w275676 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (w855932 : ∀ a : e.K, τ a = a) (w509497 : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (w727940 : τ y = y) : y ∈ e.K := by
  classical
  have hy' := w354572 e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have w769612 := w267833 e ε hε hεp hζ.pow_eq_one
  have w879066 : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, w855932, w509497, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [w879066]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, w727940, sub_self]
  have w961853 : v0 ≠ 0 := by
    intro h0
    have := (w086057 e ε hε v0 w275676).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have w220495 : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (w931071 e hW ε hε v0 w275676 Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem w769612 _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ w961853)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [w220495 j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem w245753 (ε : ℕ) (v0 : ℂ) (w961853 : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, w961853]

include e in
theorem w184483 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at w961853
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) w961853.symm

theorem w407859 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  w876173 e hW ε hε v0 (w245753 e ε v0 w961853) (w366660 e ε hε v0 w961853)
    (w136070 e hW ε hε v0 w961853) y hy h1

abbrev w763835 (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev w234336 (v0 : ℂ) : ValuationSubring (w763835 e v0) := e.w.V.comap (w763835 e v0).subtype

theorem w893420 (v0 : ℂ) (x : w763835 e v0) : x ∈ w234336 e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.w285451 _

theorem w831946 (v0 : ℂ) (x z : w234336 e v0) (hz : ((z : w763835 e v0) : ℂ) ≠ 0) :
    (∃ a : w234336 e v0, a * z = x) ↔
      e.v.ν ((x : w763835 e v0) : ℂ) ≤ e.v.ν ((z : w763835 e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (w893420 e v0 a).1 a.2
    show e.v.ν (((a : w763835 e v0) : ℂ) * ((z : w763835 e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : w763835 e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : w763835 e v0) / z, ?_⟩, ?_⟩
    · rw [w893420]
      show e.v.ν (((x : w763835 e v0) : ℂ) / ((z : w763835 e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : w763835 e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem w349030 (v0 : ℂ) (x : w234336 e v0) :
    x ∈ IsLocalRing.maximalIdeal (w234336 e v0) ↔ e.v.ν ((x : w763835 e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (w893420 e v0 x).1 x.2
  constructor
  · intro w247376
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply w247376
      have hx0 : (x : w763835 e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : w763835 e v0)⁻¹ ∈ w234336 e v0 := by
        rw [w893420]
        show e.v.ν (((x : w763835 e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : w763835 e v0) : ℂ) * ((y : w763835 e v0) : ℂ) = 1 :=
      congrArg (fun t : w234336 e v0 => ((t : w763835 e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (w893420 e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : w763835 e v0) : ℂ)) hy1
    linarith

theorem w627599 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (x : w234336 e v0) :
    x ∈ IsLocalRing.maximalIdeal (w234336 e v0) ↔ e.v.ν ((x : w763835 e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [w349030]
  constructor
  · intro h
    exact w407859 e hW ε hε v0 w961853 _ (x : w763835 e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (w086057 e ε hε v0 (w245753 e ε v0 w961853)).2

theorem w704606 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (w370381 : w234336 e v0) (w772319 : ((w370381 : w763835 e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (w234336 e v0) = Ideal.span {w370381} := by
  ext x
  rw [w627599 e hW ε hε v0 w961853, Ideal.mem_span_singleton',
    w831946 e v0 x w370381 (by rw [w772319]; exact w184483 e ε hε v0 w961853), w772319]

theorem w771612 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) (w370381 : w234336 e v0)
    (w772319 : ((w370381 : w763835 e v0) : ℂ) = v0) (n : ℕ) (x : w234336 e v0) :
    x ∈ (Ideal.span {w370381} ^ n • ⊤ : Submodule (w234336 e v0) (w234336 e v0)) ↔
      e.v.ν ((x : w763835 e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((w370381 ^ n : w234336 e v0) : w763835 e v0) : ℂ) = v0 ^ n := by
    rw [show (((w370381 ^ n : w234336 e v0) : w763835 e v0) : ℂ) = (((w370381 : w234336 e v0) : w763835 e v0) : ℂ) ^ n from rfl, w772319]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    w831946 e v0 x (w370381 ^ n) (by rw [hc]; exact pow_ne_zero _ (w184483 e ε hε v0 w961853)), hc,
    AbsoluteValue.map_pow]

theorem w557461 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) :
    IsPrincipalIdealRing (w234336 e v0) := by
  classical
  have w275676 := w245753 e ε v0 w961853
  obtain ⟨h0, h1⟩ := w086057 e ε hε v0 w275676
  have w107972 : ∀ x : w234336 e v0, ((x : w763835 e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : w763835 e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := w726314 e hW ε hε v0 w275676 (w366660 e ε hε v0 w961853)
      (w136070 e hW ε hε v0 w961853) _ (x : w763835 e v0).2 hx0
    have w532320 : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (w893420 e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg w532320]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : w763835 e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : w763835 e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : w763835 e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := w107972 x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', w831946 e v0 y x hx0, hxn]
      by_cases hy0 : ((y : w763835 e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := w107972 y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem w761643 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) :
    IsNoetherianRing (w234336 e v0) := by
  have := w557461 e hW ε hε v0 w961853
  infer_instance

theorem w815934 (hW : w460388) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have w778463 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [w264805 e]
    exact e.hϖ
  rw [hmax, w778463]
  exact hc

def w680767 (v0 : ℂ) : e.K →+* w763835 e v0 :=
  e.K.subtype.codRestrict (w763835 e v0) (fun a => w571476 e v0 _ a.2)

def w936262 (v0 : ℂ) : e.W →+* w234336 e v0 :=
  ((w680767 e v0).comp e.W.subtype).codRestrict (w234336 e v0)
    (fun a => (w893420 e v0 _).2 ((w605937 e a).1 a.2))

theorem w124623 (v0 : ℂ) (x : w234336 e v0) (hx : IsUnit x) :
    e.v.ν ((x : w763835 e v0) : ℂ) = 1 := by
  have h1 := (w893420 e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : w763835 e v0) : ℂ) < 1 := by
    rw [← w349030]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance w522127 (v0 : ℂ) : IsLocalHom (w936262 e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := w124623 e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [w605937]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem w472511 (hW : w460388) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (w234336 e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (w936262 e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (w893420 e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : w763835 e v0) : ℂ), (e.w285451 _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [w349030]
    have h : e.v.ν (((x : w763835 e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((w936262 e v0 a - x : w234336 e v0)) : w763835 e v0) : ℂ) =
        e.v.ν (((x : w763835 e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : w763835 e v0) : ℂ)) = ((x : w763835 e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem w823306 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w275676 : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (w472405 e) _).le
  obtain ⟨j, hj⟩ := w408269 e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := w086057 e ε hε v0 w275676
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← w275676, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev w487328 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (w366660 e ε hε v0 w961853)

theorem w274599 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (w487328 e ε hε v0 w961853).dim) :
    e.v.ν (((w487328 e ε hε v0 w961853).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have w275676 := w245753 e ε v0 w961853
  have hdim := w136070 e hW ε hε v0 w961853
  have h := (w692060 e hW ε hε v0 w275676 (w366660 e ε hε v0 w961853) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact w823306 e hW ε hε v0 w275676 _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem w302180 (hW : w460388) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have w778463 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [w264805 e]
    exact e.hϖ
  rw [hmax, w778463, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have w859421 : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (w605937 e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [w605937]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ w859421)

theorem w316967 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (w370381 : w234336 e v0) (w772319 : ((w370381 : w763835 e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (w234336 e v0)) (w234336 e v0) := by
  classical
  have w275676 := w245753 e ε v0 w961853
  obtain ⟨h0, h1⟩ := w086057 e ε hε v0 w275676
  have hmem := w771612 e ε hε v0 w961853 w370381 w772319
  rw [w704606 e hW ε hε v0 w961853 w370381 w772319]
  have hH : IsHausdorff (Ideal.span {w370381}) (w234336 e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : w763835 e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : w763835 e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : w763835 e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have w895930 : IsPrecomplete (Ideal.span {w370381}) (w234336 e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : w763835 e v0) : ℂ) - ((f n : w763835 e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have w527694 : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, w275676, zpow_natCast]
    let pb := w487328 e ε hε v0 w961853
    let y : w234336 e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : w763835 e v0) : ℂ), (x : w763835 e v0).2⟩
    have w537358 : ∀ (x : w234336 e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [w605937]
      have := w274599 e hW ε hε v0 w961853 (y x) 0
        (by rw [zpow_zero]; exact (w893420 e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, w537358 _ i⟩
    have w680367 : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, w302180 e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := w274599 e hW ε hε v0 w961853 (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← w527694]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (w815934 e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => w680367 i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (w302180 e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set w859874 : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have w867129 : w859874 ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (w571476 e v0 _ (L i : e.K).2) (pow_mem (w906201 e v0) _)
    have w536853 : e.v.ν w859874 ≤ 1 := by
      apply w127796 e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((w605937 e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨w859874, w867129⟩, (w893420 e v0 _).2 w536853⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : w763835 e v0) : ℂ) - w859874) ≤ e.v.ν v0 ^ n
    have w354342 : ((f (ε * n) : w763835 e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      w354572 e (w366660 e ε hε v0 w961853) (y (f (ε * n)))
    have hsplit : ((f n : w763835 e v0) : ℂ) - w859874 =
        (((f n : w763835 e v0) : ℂ) - ((f (ε * n) : w763835 e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← w354342]
      ring
    rw [hsplit]
    refine (e.v.w173738 _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply w127796 e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (w472405 e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, w275676]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem w585625 (hW : w460388) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (w961853 : v0 ^ ε = p)
    (x : w763835 e v0) (w538510 : x ∈ w234336 e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((w680767 e v0).comp e.W.subtype)
      (⟨v0, w906201 e v0⟩ : w763835 e v0) = x := by
  classical
  let pb := w487328 e ε hε v0 w961853
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have w537358 : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [w605937]
    have := w274599 e hW ε hε v0 w961853 y 0
      (by rw [zpow_zero]; exact (w893420 e v0 x).1 w538510) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, w537358 i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have w354342 := w354572 e (w366660 e ε hε v0 w961853) y
  change _ = (y : ℂ)
  rw [w354342]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem w399551 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem w183643 {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.w173738 _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def w616137 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem w916163 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (w616137 e τ hτ)).isAlgebraic
  exact h

theorem w770360 (hW : w460388) (hG : w994896) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.v463352 τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (w333658 : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have w333139 : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have w249795 : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply w036900 e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (w916163 e _ (w333139 q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ w855932
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => w855932 ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    w333658 ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := w408269 e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, w399551]
  simp only [w249795]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem w911919 (hW : w460388) (hG : w994896) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (w961853 : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.v463352 τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have w275676 := w245753 e ε v0 w961853
  obtain ⟨h0, h1⟩ := w086057 e ε hε v0 w275676
  have w579870 : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have w307765 : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact w579870.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero w307765
  have w645461 : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := w645461.trans hQ
  have w674239 : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos w674239 hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← w275676, zpow_mul, zpow_natCast]
  have w694374 : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf w333658
    obtain ⟨k, hk⟩ := w770360 e hW hG Γ hΓ Q φ z hz hzf w333658
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' w674239).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.v463352 τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ w268580 z hz hzf w333658
    obtain ⟨m, hm⟩ := w694374 z hz hzf w333658
    have w510116 := w184483 e ε hε v0 w961853
    have w029106 : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ w510116
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have w475834 : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, w268580 _ (w906201 e v0)]
    have w855932 : ∀ a : e.K, τ a = a := fun a => w268580 _ (w571476 e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos w333658
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := w435919 e hW τ hτ w855932 _ hu
    rw [map_div₀, w475834, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have w276191 : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have w365351 : ∀ τ : ℂ ≃+* ℂ, e.v463352 τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ w268580
    have w855932 : ∀ a : e.K, τ a = a := fun a => w268580 _ (w571476 e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => w855932 ⟨a, ha⟩⟩⟩
    have w308868 : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, w308868])
    by_contra w713276
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 w713276
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((w916163 e τ w855932 x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, w276191 t x hxf κ hκ]
    have hlt := hres τ hτ w268580 (τ x - x) hyA hyf hy0
    have w462571 : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.w173738 _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have w687296 : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, w719514 e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt w579870 (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have w740289 : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [w687296]
      exact w183643 e _ _ (e.v.ν.pos hy0) _ (fun i _ => w462571 i)
    have h4 := w338516 e w740289
    rw [← hsplit, hsum, AbsoluteValue.map_zero, w687296] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have w314189 := w366660 e ε hε v0 w961853
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional w314189
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨w832313 e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) w365351, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := w694374 x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def w209427 (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem w155732 (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((w209427 F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem w904203 (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (w573381 : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, w573381]
    ring

theorem w818989 (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem w573419 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (w387727 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have w777726 : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (w300698 e η 1).trans (by rw [w777726, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.w173738 _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, w777726, one_mul]
      exact ih
  have w969259 : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq w387727, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have w107733 : e.v.ν (ε : ℂ) = 1 := w719514 e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [w107733]
    exact w183643 e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := w338516 e hs
  rw [← hsplit, w969259, AbsoluteValue.map_zero, w107733] at h4
  exact zero_ne_one h4

end

theorem w081462 : w083165 := by
  unfold w083165 w564983
  intro hW hG p e ε hε hεp
  obtain ⟨v0, w961853⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨w065344, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have w375782 : w065344 ∈ e.K := w267833 e ε hε hεp hζ.pow_eq_one
  have w510116 := w184483 e ε hε v0 w961853
  have w910510 : w065344 ≠ 0 := hζ.ne_zero hε.ne'
  have w275676 := w245753 e ε v0 w961853
  have w314189 := w366660 e ε hε v0 w961853
  have hdim := w136070 e hW ε hε v0 w961853
  obtain ⟨w221587, w563615⟩ := w086057 e ε hε v0 w275676
  obtain ⟨w416359, w517240, w855932, w509497⟩ := w956240 e hW hG ε hε v0 (w065344 * v0) w961853
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, w961853])
  have w346909 : (e.v.σ v0) ^ ε = p := by rw [← map_pow, w961853, map_natCast]
  obtain ⟨ρ, w826302, w354601, w079759⟩ := w956240 e hW hG ε hε (e.v.σ v0) v0 w346909 w961853
  have w807033 : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have w012300 : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, w807033, RingEquiv.apply_symm_apply])
  have w683773 : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, w354601])
  have w551628 : ∀ a : e.K, w416359.symm a = a := fun a => w416359.injective (by rw [RingEquiv.apply_symm_apply, w855932])
  have w766563 : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [w807033, w354601]
    exact (e.σ a).2
  have w766181 : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [w683773, w012300]
    exact (e.σ.symm a).2
  have w025758 : e.v463352 (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [w826302, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ w763835 e v0, g x ∈ w763835 e v0 :=
    fun g hg x hx => w588944 e ε hε hεp v0 w961853 w314189 (g : ℂ →+* ℂ) hg x hx
  have w498977 : v0 ∈ w763835 e v0 := w906201 e v0
  have w110550 : w065344 ∈ w763835 e v0 := w571476 e v0 _ w375782
  have w772319 : (⟨v0, w498977⟩ : w763835 e v0) ∈ w234336 e v0 := (w893420 e v0 _).2 w563615.le
  let sF : w763835 e v0 ≃+* w763835 e v0 :=
    w209427 _ (e.v.σ.trans ρ) (hst _ w766563) (hst _ w766181)
  let w766737 : w763835 e v0 ≃+* w763835 e v0 :=
    w209427 _ w416359 (hst w416359 (fun a => by rw [w855932]; exact a.2)) (hst w416359.symm (fun a => by rw [w551628]; exact a.2))
  let w704305 : (w763835 e v0)ˣ := Units.mk0 ⟨v0, w498977⟩ (fun h => w510116 (congrArg Subtype.val h))
  let w343999 : (w763835 e v0)ˣ := Units.mk0 ⟨w065344, w110550⟩ (fun h => w910510 (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.v463352 g → (∀ a : e.K, g a = a) → ∀ y : w763835 e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg w333139 y hy => w435919 e hW g hg w333139 _ hy
  let T : w193074 p ε e.K (w763835 e v0) :=
    { ι := w680767 e v0
      W := e.W
      O := w234336 e v0
      ϖ := e.ϖ
      v := w704305
      ζ := w343999
      σ := e.σ
      s := sF
      τ := w766737
      int := fun a => by
        rw [w893420, w605937]
        rfl
      w630540 := ⟨(hW.2 p e).1, ⟨w761643 e hW ε hε v0 w961853, w772319,
              w704606 e hW ε hε v0 w961853 ⟨_, w772319⟩ rfl⟩, e.hϖ,
              Subtype.ext (by show v0 ^ ε = ((p : w763835 e v0) : ℂ); rw [w961853]; exact (map_natCast (w763835 e v0).subtype p).symm), e.v.hp.1, hε⟩
      w619158 := ⟨w815934 e hW, w316967 e hW ε hε v0 w961853 ⟨_, w772319⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
              w472511 e hW v0⟩
      w670872 := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext w079759, Subtype.ext w509497, Subtype.ext (w855932 ⟨w065344, w375782⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [w807033, w354601]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [w155732]
          show ((w416359 : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact w494941 e w314189 _ (RingHom.id ℂ)
            (fun a => w818989 _ _ (w855932 a) ε) (fun a => rfl)
            (by rw [w904203 _ w065344 v0 (w855932 ⟨w065344, w375782⟩) w509497 ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show w065344 ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, w197153 e hW ε hε hεp v0 w275676 w314189 hdim w065344 hζ w416359 w855932 w509497 x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (w855932 a)
        · intro i hi
          by_contra hnd
          have w713276 : w065344 ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (w065344 ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := w573419 e ε hε hεp _ hη w713276
          rw [w893420] at hi
          have hi' : e.v.ν ((w065344 ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div w221587 w563615
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [w893420, w893420]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (w025758 x))
        · rw [w893420, w893420]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (w517240 x))
        · have hx1 := (w893420 e v0 x).1 hx
          rw [w893420]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.w173738 _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact w435919 e hW ρ w826302 w354601 _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ w766563 x x.2) (pow_mem x.2 _)
          have hle := w407859 e hW ε hε v0 w961853 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (w893420 e v0 x).1 hx
          rw [w893420]
          show e.v.ν ((w416359 x - (x : ℂ)) / v0) ≤ 1
          have hlt := w435919 e hW w416359 w517240 w855932 _ hx1
          have hmem : w416359 x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst w416359 (fun a => by rw [w855932]; exact a.2) x x.2) x.2
          have hle := w407859 e hW ε hε v0 w961853 _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact w585625 e hW ε hε v0 w961853 x hx }
  refine ⟨w763835 e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => w893420 e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, w025758, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨w416359, w517240, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact w911919 e hW hG ε hε hεp v0 w961853 d hd Γ Q φ hΓ hQ x hx hxf


end w581521.w380013
