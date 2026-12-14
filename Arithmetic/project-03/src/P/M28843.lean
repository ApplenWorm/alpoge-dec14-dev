module
public import P.M82179

public section

namespace w439130.v447140.v804606

private theorem w311835 {L H : ℕ} (g a : Fin L → ℤ)
    (hg : ∀ r, |g r| ≤ w776621 L H) (ha : ∀ r, |a r| ≤ H) :
    |∑ r, g r * a r| ≤ (w806717 L H : ℤ) := by
  have hF : (0 : ℤ) ≤ w776621 L H := by positivity
  calc |∑ r, g r * a r| ≤ ∑ r, |g r * a r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin L, (w776621 L H : ℤ) * H := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hg r) (ha r) (abs_nonneg _) hF
    _ = (L : ℤ) * ((w776621 L H : ℤ) * H) := by simp
    _ ≤ (w806717 L H : ℤ) := by
        simp only [w806717]
        push_cast
        nlinarith [hF, (Nat.cast_nonneg L : (0 : ℤ) ≤ L), (Nat.cast_nonneg H : (0 : ℤ) ≤ H)]

private theorem w431926 {s L : ℕ} (f : Fin L → ℤ) (C : Fin L → Fin s → ℤ)
    (b : Fin L → ℤ) (q : Fin s → ℕ) (e : Option (Fin s) → ℕ) :
    ∑ i : Option (Fin s), (Option.elim i (-∑ r, f r * b r) fun j => ∑ r, f r * C r j) *
        ((Option.elim i 1 q : ℕ) : ℤ) ^ e i =
      -∑ r, f r * (b r - ∑ j, C r j * (q j : ℤ) ^ e (some j)) := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Nat.cast_one, one_pow, mul_one, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  ring

private theorem w294076 {ι : Type} (c : ι → ℤ) (p e e' : ι → ℕ) (I : Finset ι)
    (δ : ℕ) (hp : ∀ i, p i ≠ 0) (hI : ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i))
    (hsum : ∑ i ∈ I, c i * (p i : ℤ) ^ e i = 0) : ∑ i ∈ I, c i * (p i : ℤ) ^ e' i = 0 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have key : ∀ i ∈ I, c i * (p i : ℤ) ^ e i = (p i₀ : ℤ) ^ δ * (c i * (p i : ℤ) ^ e' i) := by
    intro i hi
    rw [(hI i hi).1, pow_add]
    rcases Nat.eq_zero_or_pos δ with h | h
    · subst h
      ring
    · rw [(hI i₀ hi₀).2 h i hi]
      ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ (by exact_mod_cast hp i₀))

private theorem w225427 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℤ)
    (P : Finset (Finset ι)) (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J)
    (w150941 : ∀ I ∈ P, ∑ i ∈ I, y i = 0) (hout : ∀ i, (∀ I ∈ P, i ∉ I) → y i = 0) :
    ∑ i, y i = 0 := by
  have hsub := Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) (f := y) (by
    intro i _ hi
    refine hout i fun I hI w894497 => hi (Finset.mem_biUnion.2 ⟨I, hI, w894497⟩))
  rw [← hsub, Finset.sum_biUnion (fun I hI J w513829 hIJ => hdisj I hI J w513829 hIJ)]
  exact Finset.sum_eq_zero w150941

theorem w995788 (A : ℕ → ℕ) : w166759 A := by
  intro w493687 hPow w204088 w824851 w285542 s L D H q C C' b hq w006533 hC hC' hb n z w050337
  obtain ⟨M, f, w646646, hMb, hfb, hiff, -⟩ := w493687 L D H C' hC'
  let c : Fin L → Option (Fin s) → ℤ := fun l i =>
    Option.elim i (-∑ r, f l r * b r) fun j => ∑ r, f l r * C r j
  let p : Option (Fin s) → ℕ := fun i => Option.elim i 1 q
  let e : Option (Fin s) → ℕ := fun i => Option.elim i 0 n
  let y : Fin L → Option (Fin s) → ℤ := fun l i => c l i * (p i : ℤ) ^ e i
  have hp0 : ∀ i, p i ≠ 0 := by
    rintro (_ | j)
    · exact one_ne_zero
    · exact (hq j).ne_zero
  have hz : ∀ r, ∑ d, C' r d * z d = b r - ∑ j, C r j * (q j : ℤ) ^ n j := by
    intro r
    linarith [w050337 r]
  have w694793 := ((hiff _).1 ⟨z, hz⟩).1
  have hy : ∀ l, ∑ i, y l i = 0 := by
    intro l
    simp only [y, c, p]
    rw [w431926 (f l) C b q e]
    simp [e, w694793 l]
  choose P w083501 w552811 w659929 using fun l => w204088 ℤ (Option (Fin s)) (y l) (hy l)
  have hcb : ∀ l i, |c l i| ≤ (w806717 L H : ℤ) := by
    rintro l (_ | j)
    · simp only [c, Option.elim_none, abs_neg]
      exact w311835 _ _ (hfb l) hb
    · exact w311835 _ _ (hfb l) fun r => hC r j
  have w465220 : ∀ I ∈ Finset.univ.biUnion P, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < w150389 A s (w806717 L H) (H + 1)) ∧
        (p i = p j → e i < e j + w150389 A s (w806717 L H) (H + 1)) := by
    intro I hI
    obtain ⟨l, -, w246029⟩ := Finset.mem_biUnion.1 hI
    refine w824851 s (w806717 L H) (H + 1) (Option (Fin s)) (by simp) (c l) p e I (hcb l) ?_ ?_
      (w083501 l I w246029)
    · rintro (_ | j)
      · exact Or.inl rfl
      · exact Or.inr (hq j)
    · rintro (_ | j)
      · simp [p]
      · exact (w006533 j).trans (Nat.le_succ H)
  obtain ⟨e', w681963, w700477, hshift⟩ := w285542 (Option (Fin s)) p e (Finset.univ.biUnion P)
    (w150389 A s (w806717 L H) (H + 1)) (w776621 L H) (w776621 L H).factorial
    (Nat.factorial_pos _) w465220
  let n' : Fin s → ℕ := fun j => e' (some j)
  let w' : Fin L → ℤ := fun r => b r - ∑ j, C r j * (q j : ℤ) ^ n' j
  have w624771 : ∀ l, ∑ r, f l r * w' r = 0 := by
    intro l
    have hsum : ∑ i, c l i * (p i : ℤ) ^ e' i = 0 := by
      refine w225427 _ (P l) (w552811 l) (fun I hI => ?_) (fun i hi => ?_)
      · obtain ⟨δ, hδ⟩ := hshift I (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hI⟩)
        exact w294076 (c l) p e e' I δ hp0 hδ (w083501 l I hI).2.2.1
      · have hyi : y l i = 0 := by
          by_contra w713276
          obtain ⟨I, hI, w894497⟩ := w659929 l i w713276
          exact hi I hI w894497
        have hci : c l i = 0 :=
          (mul_eq_zero.1 hyi).resolve_right (pow_ne_zero _ (by exact_mod_cast hp0 i))
        simp [hci]
    simp only [c, p] at hsum
    rw [w431926 (f l) C b q e'] at hsum
    simpa [w', n'] using hsum
  have hres : ∀ r, M ∣ w' r - ∑ d, C' r d * z d := by
    intro r
    have hdiff : w' r - ∑ d, C' r d * z d =
        ∑ j, C r j * ((q j : ℤ) ^ n j - (q j : ℤ) ^ n' j) := by
      rw [hz r]
      simp only [w', mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    obtain ⟨hle, ⟨t, ht⟩, w800715⟩ := w681963 (some j)
    rcases hle.lt_or_eq with hlt | heq
    · have hn : n j = n' j + t * (w776621 L H).factorial := by
        have := Nat.eq_add_of_sub_eq hle ht
        simp only [e, Option.elim_some] at this
        rw [this, mul_comm]
        ring
      rw [hn]
      exact hPow (q j) M (w776621 L H) w646646 hMb (n' j) t (w800715 hlt).1
    · have hn : n' j = n j := heq
      rw [hn, sub_self]
      exact dvd_zero M
  obtain ⟨z', hz'⟩ := (hiff w').2 ⟨w624771, z, hres⟩
  refine ⟨n', z', fun r => ?_, fun j => ?_⟩
  · have := hz' r
    simp only [w'] at this
    linarith
  · have h1 := w700477 (some j) (hq j).ne_one
    simp only [Fintype.card_option, Fintype.card_fin] at h1
    have h2 : (s + 1) * w150389 A s (w806717 L H) (H + 1) ≤
        (s + 2) * w150389 A s (w806717 L H) (H + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [w942959]
    exact h1.trans (by omega)

end w439130.v447140.v804606
