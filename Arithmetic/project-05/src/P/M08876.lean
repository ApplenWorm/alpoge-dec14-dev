import P.M46160
import P.M14500

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w052101

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w860551 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w923681 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ w271546 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ w271546 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using w860551 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w280786 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] v129527 K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ w271546 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ w271546 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have w795580 : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← w795580, Finset.sum_mul]
  exact w923681 _ _ _ fun i _ => by rw [map_pow]; exact w539713 (hX i) (e i)

omit [Fact p.Prime] in
theorem w221478 (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem w786542 (ω : ι → ℝ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p (fun _ : ι => m + 1) K ω (ω l) := by
  have w573381 : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : w199037 p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), w573381⟩ : v973332 (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [w199037, aeval_X, w711854.w181528 (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) w573381]
    rfl
  rw [e]
  refine w606670.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (w221478 (p := p) ω _ _).trans ?_
  simp only [w269440, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end w206673

section w738162
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem w442585 (ω : w667447 r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (w667447.w136368, i) ≤ M) (hb : ω (w667447.v198511, i) ≤ M) :
    w199037 p (w025609 d r m) K (w368838 K d r h i) ∈ w271546 p (w025609 d r m) K ω (δ * M) := by
  refine w280786
    ((w199037 p (w025609 d r m) K).comp (aeval ![X (w667447.w136368, i), X (w667447.v198511, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using w579604 ha (w786542 (p := p) (K := K) (m := m) ω (w667447.w136368, i))
  · simpa using w579604 hb (w786542 (p := p) (K := K) (m := m) ω (w667447.v198511, i))

theorem w837313 (ω : w667447 r × Fin d → ℝ) {M : ℝ} (w103971 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (w667447.w136368, i) ≤ M)
    (hb : ω (w667447.v198511, i) ≤ M) :
    w199037 p (w025609 d r m) K (w891719 K d r w103971 h i) ∈
      w271546 p (w025609 d r m) K ω (((w103971 : ℝ) + δ) * M) := by
  rw [w891719, map_mul, map_pow]
  refine w579604 (le_of_eq (by ring)) (w294710 (w539713 (w579604 ha
    (w786542 (p := p) (K := K) (m := m) ω (w667447.w136368, i))) w103971) (w442585 ω h i hh ha hb))

theorem w066078 (ω : w667447 r × Fin d → ℝ) {M : ℝ} (w103971 E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (w667447.w136368, i') ≤ M) :
    w199037 p (w025609 d r m) K (w026800 K d r w103971 E δ i) ∈
      w271546 p (w025609 d r m) K ω (((w103971 : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [w026800, map_mul, map_pow, map_pow, map_prod]
  have hP := w923681 (p := p) (Finset.univ.erase i)
    (fun i' => w199037 p (w025609 d r m) K (X (w667447.w136368, i'))) (fun _ => M)
    fun i' _ => w579604 (ha i') (w786542 (p := p) (K := K) (m := m) ω (w667447.w136368, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := w294710 (w539713 (w579604 (ha i) (w786542 (p := p) (K := K) (m := m) ω (w667447.w136368, i)))
    (w103971 + δ i)) (w539713 hP E)
  refine w579604 (le_of_eq ?_) H
  push_cast
  ring

theorem w027460 {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem w976434 {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem w876022 (ω : w667447 r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (w103971 κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (w667447.w136368, i) ≤ M) (hb : ∀ i, ω (w667447.v198511, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    w199037 p (w025609 d r m) K (w249105 K d r w103971 E h δ j) ∈ w271546 p (w025609 d r m) K ω
      (((d : ℝ) * ((w103971 : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((w103971 : ℝ) + δ i) * M ≤ ((w103971 : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 w103971) hM
  rw [w249105, map_mul, map_prod, map_prod]
  have h1 := w923681 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => w199037 p (w025609 d r m) K (w891719 K d r w103971 h i)) (fun _ => ((w103971 : ℝ) + κ) * M)
    fun i _ => w579604 (hδ i) (w837313 ω w103971 h i (hh i).1 (ha i) (hb i))
  have h2 := w923681 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => w199037 p (w025609 d r m) K (w026800 K d r w103971 (E ((i : ℕ) + 1)) δ i))
    (fun i => ((w103971 : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => w579604 (add_le_add_left (hδ i) _) (w066078 ω w103971 (E ((i : ℕ) + 1)) δ i ha)
  refine w579604 (le_of_eq ?_) (w294710 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, w976434,
    w027460 hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end w738162

theorem w036013 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (w701306 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1) ≤
      w336478 d q r s l m κ := by
  set P := (8 * d) ^ d * w649541 q s l m κ with w799076
  have w462571 : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : w701306 q s l m + κ ≤ P := by
    have : w701306 q s l m + κ ≤ w649541 q s l m κ := by unfold w649541; omega
    exact this.trans (Nat.le_mul_of_pos_left _ w462571)
  have w220495 : ∀ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ w220495).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : w318563 d q s l m κ (d + 1) = 8 * d * P := by
    simp only [w318563, w799076, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have w619423 : 100 * d * q * r ^ 4 * w318563 d q s l m κ (d + 1) ≤ w336478 d q r s l m κ := by
    unfold w336478
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have w694113 : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := w694113
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at w619423
  calc d * (w701306 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans w619423

end w052101

open w052101 in
theorem w075413 : w052101 := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 w080892
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := w876022 (p := p) (K := K) (r := r) (m := m) (1 : w667447 r × Fin d → ℝ) zero_le_one
      (w701306 q s l m) κ (w318563 d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) w080892
    refine w579604 ?_ H
    have hN := w036013 (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) w080892
    have hR : ((d * (w701306 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), w318563 d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (w336478 d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ w191924 q r τ := (hτ _).trans (le_max_left _ _)
    have H := w876022 (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (w701306 q s l m) κ (w318563 d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) w080892
    refine w579604 (le_of_eq ?_) H
    simp only [w911179]

end w439130.w000119.w851393
