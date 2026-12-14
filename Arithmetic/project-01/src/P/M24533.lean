import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.w789052
open Classical
variable {k L : Type} [Field k] [Field L] [Algebra k L]

def w588642 (c : Finset k) (h G : Set L) (Q : ∀ (B : Subalgebra k L), (B → ℝ) → Prop → ℝ → Prop) : Prop :=
  ∀ (B : Subalgebra k L) (K : Type) [Field K] (φ : B →+* K) (v : AbsoluteValue K ℝ) (R : ℝ), h ⊆ B → 1 ≤ R →
    (∀ x ∈ c, v (φ (algebraMap k B x)) ≤ R) → (∀ x : B, (x : L) ∈ G → v (φ x) ≤ R) → Q B (fun x => v (φ x)) (IsNonarchimedean v) R

theorem up {e e' : ℕ} {R : ℝ} (h : e ≤ e') (hR : 1 ≤ R) : e * R ^ e ≤ e' * R ^ e' :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hR h) (by positivity) (by positivity)

theorem w236842 (G : Set L) {a : L} (ha : a ∈ Algebra.adjoin k G) : ∃ (c : Finset k) (e : ℕ),
    w588642 c G G fun B w n R => ∀ x : B, (x : L) = a → w x ≤ e * R ^ e ∧ (n → w x ≤ R ^ e) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨∅, 1, fun B K _ φ v R _ _ _ h x e =>
      ⟨by simpa using h x (e ▸ ha), fun _ => by simpa using h x (e ▸ ha)⟩⟩
  | algebraMap r =>
    refine ⟨{r}, 1, fun B K _ φ v R _ _ h _ x e => ?_⟩
    have : x = algebraMap k B r := Subtype.ext e
    have q := h r (Finset.mem_singleton_self r)
    exact ⟨by simpa [this] using q, fun _ => by simpa [this] using q⟩
  | add a b ha hb iha ihb =>
    obtain ⟨c, e, iha⟩ := iha
    obtain ⟨c', e', ihb⟩ := ihb
    refine ⟨c ∪ c', e + e', fun B K _ φ v R hB hR h1 h2 x hx => ?_⟩
    have l := Algebra.adjoin_le (R := k) hB
    obtain ⟨a1, a2⟩ := iha B K φ v R hB hR (fun x m => h1 x (Finset.mem_union_left _ m)) h2 ⟨a, l ha⟩ rfl
    obtain ⟨w747348, w583709⟩ := ihb B K φ v R hB hR (fun x m => h1 x (Finset.mem_union_right _ m)) h2 ⟨b, l hb⟩ rfl
    have : x = ⟨a, l ha⟩ + ⟨b, l hb⟩ := Subtype.ext hx
    have p1 := pow_le_pow_right₀ hR (Nat.le_add_right e e')
    have p2 := pow_le_pow_right₀ hR (Nat.le_add_left e' e)
    simp only [this, map_add] at a1 a2 w747348 w583709 ⊢
    refine ⟨(v.add_le _ _).trans ?_, fun n => (n _ _).trans (max_le ((a2 n).trans p1) ((w583709 n).trans p2))⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add (a1.trans (mul_le_mul_of_nonneg_left p1 e.cast_nonneg)) (w747348.trans (mul_le_mul_of_nonneg_left p2 e'.cast_nonneg))
  | mul a b ha hb iha ihb =>
    obtain ⟨c, e, iha⟩ := iha
    obtain ⟨c', e', ihb⟩ := ihb
    refine ⟨c ∪ c', e * e' + (e + e'), fun B K _ φ v R hB hR h1 h2 x hx => ?_⟩
    have l := Algebra.adjoin_le (R := k) hB
    obtain ⟨a1, a2⟩ := iha B K φ v R hB hR (fun x m => h1 x (Finset.mem_union_left _ m)) h2 ⟨a, l ha⟩ rfl
    obtain ⟨w747348, w583709⟩ := ihb B K φ v R hB hR (fun x m => h1 x (Finset.mem_union_right _ m)) h2 ⟨b, l hb⟩ rfl
    have : x = ⟨a, l ha⟩ * ⟨b, l hb⟩ := Subtype.ext hx
    have p1 : R ^ e * R ^ e' ≤ R ^ (e * e' + (e + e')) := (pow_add R e e').ge.trans (pow_le_pow_right₀ hR (Nat.le_add_left _ _))
    have w669257 : 0 ≤ R := zero_le_one.trans hR
    simp only [this, map_mul] at a1 a2 w747348 w583709 ⊢
    refine ⟨(mul_le_mul a1 w747348 (v.nonneg _) (by positivity)).trans ?_,
      fun n => (mul_le_mul (a2 n) (w583709 n) (v.nonneg _) (by positivity)).trans p1⟩
    rw [mul_mul_mul_comm]
    exact mul_le_mul (by exact_mod_cast Nat.le_add_right _ _) p1 (by positivity) (by positivity)

variable {ι : Type} [Fintype ι]

theorem v791575 (S : Set L) (t : ι → L) (t0 : ∀ i, t i ≠ 0)
    (H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → S ⊆ O → ∃ i, t i ∈ O) :
    ∃ a : ι → L, (∀ i, a i ∈ Algebra.adjoin k (S ∪ Set.range fun i => (t i)⁻¹)) ∧ ∑ i, a i * (t i)⁻¹ = 1 := by
  generalize hA : Algebra.adjoin k (S ∪ Set.range fun i => (t i)⁻¹) = A
  have hs : (S ∪ Set.range fun i => (t i)⁻¹) ⊆ A := hA ▸ Algebra.subset_adjoin
  let y : ι → A.toSubring := fun i => ⟨(t i)⁻¹, hs (Or.inr ⟨i, rfl⟩)⟩
  have : Ideal.span (Set.range y) = ⊤ := by
    by_contra hI
    obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨i, hi⟩ := H O (fun c => h1 (A.algebraMap_mem c)) fun x hx => h1 (hs (Or.inl hx))
    have h3 : (t i)⁻¹ ∈ O.nonunits := h2 ⟨y i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (t0 i)))] at h3
    exact absurd ((O.valuation_le_one_iff _).2 hi) (not_le.2 h3)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 this)
  refine ⟨fun i => a i, fun i => (a i).2, ?_⟩
  have := congrArg A.toSubring.subtype ha
  rw [map_sum, map_one] at this
  exact this

theorem v122109 (S h : Set L) (t : ι → L) (hS : S ⊆ h) (ht : ∀ i, (t i)⁻¹ ∈ h)
    (H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → S ⊆ O → ∃ i, t i ∈ O) : ∃ (c : Finset k) (e : ℕ),
    w588642 c h S fun B w n R => ∀ x : ι → B, (∀ i, (x i : L) = t i) → (∃ i, w (x i) ≤ e * R ^ e) ∧ (n → ∃ i, w (x i) ≤ R ^ e) := by
  by_cases t0 : ∀ i, t i ≠ 0
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 t0
    refine ⟨∅, 0, fun B K _ φ v R _ _ _ _ x hx => ?_⟩
    have : x i = 0 := Subtype.ext ((hx i).trans (not_not.1 hi))
    exact ⟨⟨i, by simp [this]⟩, fun _ => ⟨i, by simp [this]⟩⟩
  obtain ⟨a, ha, e1⟩ := v791575 S t t0 H
  choose c e hc using fun i => w236842 _ (ha i)
  obtain ⟨E, hE⟩ : ∃ E, ∀ i, e i ≤ E := ⟨∑ i, e i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  refine ⟨Finset.univ.biUnion c, Fintype.card ι * E + 1 + E, fun B K _ φ v R hB hR h1 h2 x hx => ?_⟩
  have hG : (S ∪ Set.range fun i => (t i)⁻¹) ⊆ B := by
    rintro y (m | ⟨i, rfl⟩)
    exacts [hB (hS m), hB (ht i)]
  have l := Algebra.adjoin_le (R := k) hG
  let y : ι → B := fun i => ⟨(t i)⁻¹, hB (ht i)⟩
  let b : ι → B := fun i => ⟨a i, l (ha i)⟩
  have e2 : ∑ i, φ (b i) * φ (y i) = 1 := by
    have : ∑ i, b i * y i = 1 := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact e1)
    simp only [← map_mul]
    rw [← map_sum, this, map_one]
  have w694113 : ∀ i, v (φ (y i)) * v (φ (x i)) = 1 := fun i => by
    have : y i * x i = 1 := Subtype.ext (by rw [MulMemClass.coe_mul, hx i]; exact inv_mul_cancel₀ (t0 i))
    rw [← map_mul, ← map_mul, this, map_one, map_one]
  have w669257 : 0 < R := zero_lt_one.trans_le hR
  have key : ∀ M, 1 ≤ M → (∀ i, M < v (φ (x i))) → ∀ i, v (φ (y i)) * M < 1 ∧ v (φ (b i)) ≤ E * R ^ E ∧
      (IsNonarchimedean v → v (φ (b i)) ≤ R ^ E) := by
    intro M hM h
    have s : ∀ i, v (φ (y i)) * M < 1 := fun i => by
      have w253539 : 0 < v (φ (y i)) := lt_of_le_of_ne (v.nonneg _) fun z => by simpa [← z] using w694113 i
      rw [← w694113 i]
      exact mul_lt_mul_of_pos_left (h i) w253539
    intro i
    obtain ⟨a1, a2⟩ := hc i B K φ v R hG hR (fun x m => h1 x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)) (by
      rintro z (m | ⟨j, m⟩)
      · exact h2 z m
      · have : z = y j := Subtype.ext m.symm
        rw [this]
        nlinarith [s j, v.nonneg (φ (y j))]) (b i) rfl
    exact ⟨s i, a1.trans (up (hE i) hR), fun n => (a2 n).trans (pow_le_pow_right₀ hR (hE i))⟩
  have p1 : R ^ E ≤ R ^ (Fintype.card ι * E + 1 + E) := pow_le_pow_right₀ hR (Nat.le_add_left _ _)
  have p0 : 1 ≤ R ^ E := one_le_pow₀ hR
  constructor
  · by_contra z
    have p2 : (Fintype.card ι * E + 1) * R ^ E ≤ (Fintype.card ι * E + 1 + E : ℕ) * R ^ (Fintype.card ι * E + 1 + E) :=
      mul_le_mul (by exact_mod_cast Nat.le_add_right _ _) p1 (by positivity) (by positivity)
    have w042049 : (0 : ℝ) ≤ Fintype.card ι * E := by positivity
    have := key ((Fintype.card ι * E + 1) * R ^ E) (by nlinarith) fun i => p2.trans_lt (not_le.1 fun q => z ⟨i, q⟩)
    generalize hM : (Fintype.card ι * E + 1) * R ^ E = M at this
    have M0 : 0 ≤ M := by rw [← hM]; positivity
    have w087246 : 1 ≤ ∑ i, v (φ (b i) * φ (y i)) := by
      rw [← v.map_one, ← e2]
      exact v.sum_le _ _
    have w105579 : (∑ i, v (φ (b i) * φ (y i))) * M ≤ Fintype.card ι * (E * R ^ E) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ (E * R ^ E) fun i _ => ?_).trans (by simp)
      rw [map_mul, mul_assoc]
      exact (mul_le_of_le_one_right (v.nonneg _) (this i).1.le).trans (this i).2.1
    nlinarith
  · intro n
    by_contra z
    have := key (R ^ E) p0 fun i => p1.trans_lt (not_le.1 fun q => z ⟨i, q⟩)
    have q : v (∑ i, φ (b i) * φ (y i)) < 1 :=
      Finset.sum_induction _ (fun x => v x < 1) (fun a b ha hb => (n a b).trans_lt (max_lt ha hb)) (by simp) fun i _ => by
        rw [map_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left ((this i).2.2 n) (v.nonneg _)).trans_lt (this i).1
    rw [e2, v.map_one] at q
    exact lt_irrefl _ q

theorem v044035 (S : Finset L) (T : ι → Finset L)
    (H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (S : Set L) ⊆ O → ∃ i, (T i : Set L) ⊆ O) :
    ∃ (c : Finset k) (e : ℕ) (h : Finset L), w588642 c (h : Set L) (S : Set L) fun B w n R => (∃ i, ∀ x : B, (x : L) ∈ T i → w x ≤ e * R ^ e) ∧
      (n → ∃ i, ∀ x : B, (x : L) ∈ T i → w x ≤ R ^ e) := by
  obtain ⟨h, h1, h2⟩ : ∃ h : Finset L, S ⊆ h ∧ ∀ i, ∀ x ∈ T i, x⁻¹ ∈ h :=
    ⟨S ∪ (Finset.univ.biUnion T).image (·⁻¹), Finset.subset_union_left, fun i x m =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩))⟩
  choose c e hc using fun t : ∀ i, T i => v122109 (k := k) S h (fun i => (t i : L)) h1 (fun i => h2 i _ (t i).2)
    fun O a b => (H O a b).imp fun i m => m (t i).2
  obtain ⟨E, hE⟩ : ∃ E, ∀ t, e t ≤ E := ⟨∑ t, e t, fun t => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)⟩
  refine ⟨Finset.univ.biUnion c, E, h, fun B K _ φ v R hB hR a b => ?_⟩
  have key := fun t => hc t B K φ v R hB hR (fun x m => a x (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, m⟩)) b
  have ch : ∀ M, (¬ ∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ M) → ∃ x : ι → B, (∀ i, (x i : L) ∈ T i) ∧ ∀ i, M < v (φ (x i)) := by
    intro M z
    have : ∀ i, ∃ x : B, (x : L) ∈ T i ∧ M < v (φ x) := fun i => by
      by_contra q
      exact z ⟨i, fun x m => not_lt.1 fun r => q ⟨x, m, r⟩⟩
    choose x x1 w838305 using this
    exact ⟨x, x1, w838305⟩
  constructor
  · by_contra z
    obtain ⟨x, x1, w838305⟩ := ch _ z
    obtain ⟨i, hi⟩ := (key (fun i => ⟨x i, x1 i⟩) x fun _ => rfl).1
    exact absurd (hi.trans (up (hE _) hR)) (not_le.2 (w838305 i))
  · intro n
    by_contra z
    obtain ⟨x, x1, w838305⟩ := ch _ z
    obtain ⟨i, hi⟩ := (key (fun i => ⟨x i, x1 i⟩) x fun _ => rfl).2 n
    exact absurd (hi.trans (pow_le_pow_right₀ hR (hE _))) (not_le.2 (w838305 i))
end w675311.w789052
