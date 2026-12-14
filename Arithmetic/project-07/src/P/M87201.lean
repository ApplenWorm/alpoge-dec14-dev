module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w070018

def w687649 : w260135 ≃ₐ[ℚ] w260135 := renameEquiv ℚ (Equiv.swap 0 1)

lemma w436045 (z : ℚ × ℚ) : w284285 w687649 z = (z.2, z.1) := by
  simp [w284285, w687649, ev]

lemma w848238 : w284285 w687649 0 = 0 := by
  simp [w436045]

lemma w767285 (f : w260135) : w687649 (w687649 f) = f := by
  simp only [w687649, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma w086875 (f : w260135) : (w687649 f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (w687649 f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (w687649 f) = f from w767285 f] at h

lemma w833839 (f : w260135) : (w687649 f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [w687649] using h

lemma v017624 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma w451036 {f : w260135} (hf : f ≠ 0) : v256876 f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [v017624] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have w713276 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support w713276 (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, v017624]
    simp [wt]

lemma w882445 {g : w260135} {lam μ : ℚ} (h : v256876 g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma w440916 {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ w960669 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [w960669]

lemma w645872 {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ w447486 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [w447486]

lemma w161337 {f : w260135} (h : f.degreeOf 1 ≤ 1) : w850933 f w483981 := by
  refine ⟨w687649, 0, w848238, by rw [w833839]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [w436045]
  exact ⟨hc.le, ht.le⟩

lemma w529835 {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    w447486 lam a κ c ⊆ w447486 lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma w661148 (hL : w415724) (f : w260135) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, w731249 f (T a)) : w731249 f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma w641410 (hL : w415724) (f : w260135) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, w518530 (w447486 lam a) (w731249 f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, w731249 f (w447486 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨w579632, w032096, w372949, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ w579632, max c w032096, lt_min hκ w372949, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (w529835 (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (w529835 (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end w070018

open w070018 in
theorem w742863 : w219740 := by
  intro hL hA hM hT hS w403735 f hf
  by_cases w217862 : w733592 f w483981
  · exact Or.inr w217862
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (w161337 hd)) w217862
  have w469865 : 2 ≤ f.degreeOf 1 := by omega
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : v256876 f 1 (f.totalDegree : ℚ) := w451036 w029106
  obtain ⟨w525533, c1, w169478, hc1, h1⟩ : w518530 (w960669 1) (w731249 f) := by
    have hsub : w518530 (w960669 1) (· ⊆ w483981) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [w440916] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases w403735 f 1 w029106 one_pos w483981 hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h w217862
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨w607539, c2, w690720, w009678, h2⟩ : w518530 (w960669 1) (w731249 (w687649 f)) := by
    have hg0 : w687649 f ≠ 0 := by
      intro h
      exact w029106 (by simpa using congrArg w687649.symm h)
    have hgd : 3 ≤ (w687649 f).totalDegree := by rwa [w086875]
    have hsub : w518530 (w960669 1) (· ⊆ w284285 w687649 ⁻¹' w483981) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [w440916] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, w436045]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases w403735 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT w687649 f w483981 w848238).2.2.2.2.2.1 h) w217862
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : w731249 f (w284285 w687649 '' w960669 1 w607539 c2) :=
    (hT w687649 f (w960669 1 w607539 c2) w848238).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [w436045]⟩) h2
  set p := (v859438 f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < v490912 f 1 (f.totalDegree : ℚ) a) with hR
  have w465604 : ∀ a : ℝ, 0 < a → 0 < v490912 f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [v490912] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have w391748 : ∀ a ∈ R, w518530 (w447486 1 a) (w731249 f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : w518530 (w447486 1 a) (· ⊆ w483981) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [w645872] at hz
      have h' := (abs_le.1 hz.1).1
      have w573381 : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast w573381.le⟩⟩
    rcases hS f 1 _ a w483981 htop one_pos ha0 hm hsub hf w469865 (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => w403735 g n (w882445 hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h w217862
  obtain ⟨w017321, w915672, w505829, hc3, h3⟩ := w641410 hL f 1 R w391748
  have w977972 : w731249 f (⋃ a ∈ R, w447486 1 a w017321 w915672) := w661148 hL f R _ h3
  set A : ℚ := (⌈1 / w607539⌉₊ : ℚ) with w948971
  have hA1 : 1 / w607539 ≤ (A : ℝ) := by
    rw [w948971, Rat.cast_natCast]
    exact Nat.le_ceil _
  have w671926 : (0 : ℝ) ≤ A := by
    rw [w948971, Rat.cast_natCast]
    positivity
  have hκ : 0 < min w525533 w017321 := lt_min w169478 w505829
  obtain ⟨w905775, w148024, hdom⟩ := hA f 1 _ (min w525533 w017321) A htop one_pos hκ
  have h4 : w731249 f
      (w960669 1 A w905775 \ (w960669 1 (min w525533 w017321) w905775 ∪ w566830 f 1 f.totalDegree (min w525533 w017321) w905775)) := by
    refine hM f _ hdom (fun z hz => ?_) hf w469865 (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := w440916.1 hz.1
      have w573381 : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast w573381⟩
    · have hz' := (w440916.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max w915672 w905775)⌉₊
  have hnr : max (max c1 c2) (max w915672 w905775) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : w915672 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have w520164 : w905775 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : w483981 ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ w960669 1 w525533 c1 ∪
      w284285 w687649 '' w960669 1 w607539 c2 ∪
      (w960669 1 A w905775 \ (w960669 1 (min w525533 w017321) w905775 ∪ w566830 f 1 f.totalDegree (min w525533 w017321) w905775)) ∪
      ⋃ a ∈ R, w447486 1 a w017321 w915672 := by
    rintro z ⟨hu, w573381⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg w573381])))))
    have w860678 : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have w012822 : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have w961853 : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ w525533 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (w440916.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ w607539 * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        w440916.2 ⟨by exact_mod_cast w961853, h42, by simp; linarith⟩,
        by simp [w436045]⟩))
    by_cases w103511 : z ∈ w566830 f 1 f.totalDegree (min w525533 w017321) w905775
    · obtain ⟨a, ha, hm, hza⟩ := w103511
      rw [w645872] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, w465604 a ha hm, w645872.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) w961853.le)
    · refine Or.inl (Or.inr ⟨w440916.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * w607539 := by rwa [div_le_iff₀ w690720] at hA1
        have hlt : w607539 * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * w607539) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (w607539 * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le w671926
      · rintro (hz | hz)
        · have hz' := (w440916.1 hz).2.1
          have : (min w525533 w017321) * (z.2 : ℝ) ≤ w525533 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) w961853.le
          exact h31 (by linarith)
        · exact w103511 hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) w977972

end w439130.v648205.w626428
