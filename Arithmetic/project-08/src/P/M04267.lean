import P.M63488
import P.M54125
import P.M14500

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w377059 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w631904 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w736088 {σ : Type} (s : Finset σ) (f : σ → v129527 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ w271546 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ w271546 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using w377059 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self a s)) (ih fun i w368838 => h i (Finset.mem_insert_of_mem w368838))

theorem w836732 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] v129527 K dep) {ω : ι → ℝ} {M : ℝ}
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
  exact w736088 _ _ _ fun i _ => by rw [map_pow]; exact w539713 (hX i) (e i)

omit [Fact p.Prime] in
theorem w392063 (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
    v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem w097476 (ω : ι → ℝ) (l : ι) :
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
  refine (w392063 (p := p) ω _ _).trans ?_
  simp only [w269440, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem w288681 (ω : v574918 r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (v574918.a, i) ≤ M) (hc : ω (v574918.c, i) ≤ M) :
    w199037 p (w225893 d r m) K (w368838 K d r h i) ∈ w271546 p (w225893 d r m) K ω (δ * M) := by
  refine w836732 ((w199037 p (w225893 d r m) K).comp (aeval ![X (v574918.a, i), X (v574918.c, i) - X (v574918.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using w631904 ha (w097476 (p := p) (K := K) (m := m) ω (v574918.a, i))
  · simpa using Submodule.sub_mem _ (w631904 hc (w097476 (p := p) (K := K) (m := m) ω (v574918.c, i)))
      (w631904 ha (w097476 (p := p) (K := K) (m := m) ω (v574918.a, i)))

theorem w117217 (ω : v574918 r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    w199037 p (w225893 d r m) K (w026800 K d r κ δ i) ∈ w271546 p (w225893 d r m) K ω
      (δ * ω (v574918.c, i) + (w666467 d κ i : ℝ) * (ω (v574918.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (v574918.c, i'))) := by
  simp only [w026800, map_mul, map_pow, map_prod]
  have hP := w736088 (p := p) (Finset.univ.erase i) (fun i' => w199037 p (w225893 d r m) K (X (v574918.c, i')))
    (fun i' => ω (v574918.c, i')) fun i' _ => w097476 (p := p) (K := K) (m := m) ω (v574918.c, i')
  have := w294710 (w294710 (w539713 (w097476 (p := p) (K := K) (m := m) ω (v574918.c, i)) δ)
    (w539713 (w097476 (p := p) (K := K) (m := m) ω (v574918.m, i)) (w666467 d κ i))) (w539713 hP (w666467 d κ i))
  convert this using 2
  ring

theorem w131121 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem w039661 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem w199549 {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem w532158 (ω : v574918 r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (v574918.a, i) ≤ M) (hc : ∀ i, ω (v574918.c, i) ≤ M)
    (hE : ∀ i, ω (v574918.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (v574918.c, i') ≤ E) (j : ℕ) :
    w199037 p (w225893 d r m) K (w249105 K d r h κ δ j) ∈ w271546 p (w225893 d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (w666467 d κ i : ℝ)) := by
  rw [w249105, map_mul, map_prod, map_prod]
  have h1 := w736088 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => w199037 p (w225893 d r m) K (w368838 K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => w288681 ω h hh i (ha i) (hc i)
  have h2 := w736088 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => w199037 p (w225893 d r m) K (w026800 K d r κ δ i)) (fun i => (δ : ℝ) * M + (w666467 d κ i : ℝ) * E)
    fun i _ => w631904 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (w117217 ω κ δ i)
  refine w631904 (le_of_eq ?_) (w294710 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, w199549, ← Finset.sum_mul]
  ring

end F

theorem w600610 : w892280 := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 w080892
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (w666467 d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (w354531 d κ (k + 1) : ℝ) :=
    w131121 w080892 (fun k => (w354531 d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := w532158 (p := p) (K := w357961.w080701.w702044 p) (r := r) (m := m) (1 : v574918 r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [w039661 hd]; linarith) (j + 1)
    refine w631904 ?_ H
    rw [hsum]
    have h1 := w094071 hd κ (j + 1)
    have h2 := w131521 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := w948605 hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * w354531 d κ (d + 1) ≤ w500368 d r s l m κ := by
      have w911673 : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (w355979 m * (l + s + 1) + w354531 d κ (d + 1)) w911673
      unfold w500368
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), w354531 d κ (k + 1) ≤ w500368 d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), w354531 d κ (k + 1) : ℕ) : ℝ) ≤ (w500368 d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ v574918.a) (max (τ v574918.b) (τ v574918.c)) := (hτ _).trans (le_max_left _ _)
    have H := w532158 (p := p) (K := w357961.w080701.w702044 p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ v574918.a) (max (τ v574918.b) (τ v574918.c))) (E := ((d : ℝ) - 1) * τ v574918.c + τ v574918.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [w039661 hd i]; linarith) (j + 1)
    refine w631904 ?_ H
    simp only [w868153]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ v574918.a) (max (τ v574918.b) (τ v574918.c)) ≤ d * κ * max (τ v574918.a) (max (τ v574918.b) (τ v574918.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end w439130.A
