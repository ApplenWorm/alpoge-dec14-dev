import P.M76444

noncomputable section

open Filter
open scoped Classical Pointwise

namespace w439130.w893729.v425721.w990042

variable (hS : w628161) {K : Type} [Field K] (A : Subfield K)
include hS

theorem w621365 (τ : v359570 K) (S : Finset K) : 0 ≤ τ.v479243 S := ((hS K S S).1 τ).1

theorem v789672 (τ : v359570 K) (S T : Finset K) : τ.v479243 (S ∪ T) = max (τ.v479243 S) (τ.v479243 T) :=
  ((hS K S T).1 τ).2.1

theorem v609092 (τ : v359570 K) (a : K) : τ.v479243 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem w879822 (S T : Finset K) : ∀ᶠ τ in gen K, τ.v479243 (S * T) = τ.v479243 S * τ.v479243 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem w397911 {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.v479243 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem w976149 {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.v479243 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (w621365 hS τ T)

omit hS in
theorem v343309 {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem w180239 {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem w860079 {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', w918091⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 w918091⟩

omit hS in
theorem w471473 {f g : v359570 K → ℝ} (hf : v174850 A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : v174850 A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem w420964 {f : v359570 K → ℝ} (hf : v174850 A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (w621365 hS τ S) (w621365 hS τ T)

theorem w328476 : ∀ᶠ τ in gen K, τ.v479243 {1} = 1 :=
  w142993.one.mono fun τ h => by rw [v609092 hS, h, map_one]

theorem w581541 (f : ∀ τ : v359570 K, τ.k) (hf : w851393 A f) : v174850 A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, w328476 hS] with τ h1 h2
  rw [h2, div_one, v609092 hS, h1]

theorem w329364 : v174850 A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [w976149 hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem w854813 : v174850 A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [w328476 hS] with τ h
  rw [h, div_one]

theorem w459898 {f g : v359570 K → ℝ} (hf : v174850 A f) (hg : v174850 A g) : v174850 A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, w146135, ht, hf⟩ := hf
  obtain ⟨S', T', w294705, w632569, ht', hg⟩ := hg
  refine ⟨S * S', T * T', v343309 A hSA w294705, v343309 A w146135 w632569, w860079 ht ht', ?_⟩
  filter_upwards [hf, hg, w879822 hS S S', w879822 hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem w797668 {f : v359570 K → ℝ} (hf : v174850 A f) : v174850 A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, w146135, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, w146135, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine w471473 A (w329364 hS A) ?_
    filter_upwards [hf', w976149 hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem w277453 {f g : v359570 K → ℝ} (hf : v174850 A f) (hg : v174850 A g) :
    v174850 A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, w146135, ht, hf⟩ := hf
  obtain ⟨S', T', w294705, w632569, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', w180239 A (v343309 A hSA w632569) (v343309 A w294705 w146135),
    v343309 A w146135 w632569, w860079 ht ht', ?_⟩
  filter_upwards [hf, hg, w879822 hS S T', w879822 hS S' T, w879822 hS T T',
    w397911 hS ht, w397911 hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, v789672 hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.v479243 T) (τ.v479243 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem w886650 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem w127690 {f g : v359570 K → ℝ} (hf : v174850 A f) (hg : v174850 A g) :
    v174850 A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, w146135, ht, hf'⟩ := id hf
  obtain ⟨S', T', w294705, w632569, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine w471473 A (w797668 hS A (w277453 hS A (w797668 hS A hf) (w797668 hS A hg))) ?_
      filter_upwards [hf', hg', w397911 hS hs, w397911 hS hs', w397911 hS ht,
        w397911 hS ht'] with τ h1 h2 p1 p2 w042049 w182631
      rw [w886650 (h1 ▸ div_pos p1 w042049) (h2 ▸ div_pos p2 w182631)]
    · refine w471473 A (w329364 hS A) ?_
      filter_upwards [hg', w976149 hS hs', w420964 hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine w471473 A (w329364 hS A) ?_
    filter_upwards [hf', w976149 hS hs, w420964 hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem w669855 {f : v359570 K → ℝ} (hf : v174850 A f) (n : ℕ) : v174850 A fun τ => f τ ^ n := by
  induction n with
  | zero => exact w471473 A (w854813 hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact w471473 A (w459898 hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem w047133 (ι : Type) (s : Finset ι) (f : ι → v359570 K → ℝ) (hf : ∀ i ∈ s, v174850 A (f i)) :
    v174850 A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact w471473 A (w854813 hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine w471473 A (w459898 hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem w059627 (ι : Type) [Finite ι] (f : ι → v359570 K → ℝ) (hf : ∀ i, v174850 A (f i)) :
    v174850 A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact w471473 A (w329364 hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), v174850 A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact w471473 A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine w471473 A (w277453 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact w471473 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem w203179 (ι : Type) [Finite ι] (f : ι → v359570 K → ℝ) (hf : ∀ i, v174850 A (f i)) :
    v174850 A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact w471473 A (w329364 hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), v174850 A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact w471473 A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine w471473 A (w127690 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact w471473 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end w439130.w893729.v425721.w990042

namespace w439130.w893729.v425721

open w990042 in
theorem w764604 : w380478 := fun hS _ _ A =>
  { congr := fun _ _ hf h => w471473 A hf h
    atom := w581541 hS A
    zero := w329364 hS A
    one := w854813 hS A
    mul := fun _ _ => w459898 hS A
    inv := fun _ => w797668 hS A
    pow := fun _ n hf => w669855 hS A hf n
    max := fun _ _ => w277453 hS A
    min := fun _ _ => w127690 hS A
    prod := w047133 hS A
    sup := w059627 hS A
    inf := w203179 hS A }

end w439130.w893729.v425721
