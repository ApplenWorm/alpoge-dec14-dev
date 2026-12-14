import P.M28137
section

noncomputable section
namespace w403962.w560503
open w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w282988 {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K 1 γ ≤ w271546 p dep K 1 γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w768808 {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : v129527 K dep) ∈ w271546 p dep K 1 γ := by
  refine w606670.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [v957260] using hγ

private theorem w493354 {α : Type} (s : Finset α) (f : α → v129527 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ w271546 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ w271546 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using w768808 p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

private theorem w710117 (J : Submodule K (v129527 K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z
    y : v129527 K dep}
    (hz : z ∈ w271546 p dep K 1 e) (hy : y ∈ J * w271546 p dep K 1 D) : z * y ∈ J * w271546 p dep K 1 D' := by
  have w513829 : J * w271546 p dep K 1 D ≤ (J * w271546 p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (w282988 p hle (w294710 hq hz))
  exact Submodule.mem_comap.1 (w513829 hy)

theorem w271430 {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (v129527 K
    dep))
    (v A : τ → v129527 K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (w573381 : ∀ g, v g ∈ w271546 p dep K 1 1)
    (hA : ∀ g, A g ∈ w271546 p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : v129527 K dep} {D : ℝ}
    (hP0 : P ∈ w271546 p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * w271546 p dep K 1 (D + Fintype.card τ * T * (1 + ∑
        g, G g)) ⊔
      J * w271546 p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have w831488 : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, w681963⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← w681963]
  have w739702 : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [w681963]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have w190810 : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   w190810 (w282988 p w739702 (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, w591657⟩ : ∃ W : τ → v129527 K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' :=
      ⟨_, rfl⟩
  obtain ⟨S, w677583⟩ : ∃ S : v129527 K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have w298649 : S - C c ∈ J := by rw [w677583, w591657]; exact hrel
  have w133151 : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [w591657]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ w271546 p dep K 1 (L - 1) := by
    intro g
    rw [w591657]
    refine w282988 p ?_ (w493354 p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => w539713 (w573381 g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have w456188 : ∀ g, A g * W g ∈ w271546 p dep K 1 L := by
    intro g
    have h := w294710 (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ w271546 p dep K 1 L := by rw [w677583]; exact sum_mem fun g _ => w456188 g
  obtain ⟨R, w726349⟩ : ∃ R : v129527 K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have w969259 : R * (S - C c) = S ^ n - C c ^ n := by rw [w726349]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ w271546 p dep K 1 (n * L) := by
    rw [w726349]
    refine sum_mem fun i hi => ?_
    have h1 := w294710 (w539713 hS i) (w768808 p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine w282988 p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have w513829 : (S ^ n - C c ^ n) * P ∈ J * w271546 p dep K 1 e := by
    rw [← w969259, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul w298649 (w282988 p (by rw [w681963]; linarith) (w294710 hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * w271546 p dep K 1 e ⊔ J * w271546 p dep
      K 1 e := by
    rw [w677583, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, w174419, w165002⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (w174419 hi)).2
    have w028406 : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← w165002, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [w165002, Fintype.card_fin] at h
      exact_mod_cast h
    have w607361 : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have w762939 : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left w831488 (Nat.cast_nonneg T)
    have hQ := w493354 p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => w456188 (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, w028406]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, w255491⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← w255491, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by
              rw [pow_mul]; ring, w133151 g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, w282988 p ?_ (w294710 (w294710 (w539713
          (hA g) T) hQ) hq), rfl⟩
      rw [w681963]; linarith
    · exact w710117 p J (by rw [w681963]; linarith) (w294710 (w539713 (w456188 g) T) hQ) hy
  have w621878 : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * w271546 p dep K 1 e ⊔ J * w271546
      p dep K 1 e := by
    rw [w621878]; exact sub_mem hSn (Submodule.mem_sup_right w513829)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end w403962.w560503
