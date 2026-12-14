module
public import P.M55174

@[expose] public section

namespace w387988

open Polynomial w703637

private lemma w758541 {a : ℤ} (ha : w074685 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma w583478 {a b : ℤ} (ha : w074685 2 a)
    (hb : w074685 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have w055743 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have w083233 : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := w758541 ha
  have w718680 := w758541 hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 w055743
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) w083233
    simp only [Nat.factorization_mul ha0 w055743, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := w718680.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have w201631 : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at w201631
    linarith [neg_mul b b]

private lemma w246442 {f : ℤ[X]} (w795580 : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have w713276 : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have w495259 := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots w713276, IsRoot.def, eval_sub, eval_C, w495259, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma w178726 {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (w423081 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have w602379 := (Finset.mem_filter.mp hk).1
    have w105152 := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨w602379, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans w105152⟩)
    · exact Finset.mem_filter.mpr ⟨hm, w105152.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => w423081 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem w847702 : w386715 := by
  intro N₀ D hL f hsep w795580 H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => w074685 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have w941848 : s ⊆ T := Finset.filter_subset _ _
  have w806241 : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have w559697 : ∀ n : ℕ, n ∈ s → w074685 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (w941848 hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    w178726 fun v => w246442 w795580 T v
  refine ⟨s, w941848.trans w806241, ?_, fun n hn => (w559697 n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast w795580
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := w583478 (w559697 m hm) (w559697 n hn) hsq
    have w159613 := (Finset.mem_filter.mp hm).2
    have w496521 := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (w159613 n (w941848 hn) heq.symm) (w496521 m (w941848 hm) heq))

end w387988
