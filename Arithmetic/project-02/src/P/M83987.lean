import P.M40050
import P.M32220

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w409581

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w968697 (X : Frame k F) (n : ℤ) (z : F) (P : w877358 k F) (i : ℤ)
    (h1 : ∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g)
    (h2 : ∀ i (c : k) f, P.v010477 z i (c • f) = c * P.v010477 z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = v325187 X n z P i q :=
  ⟨{ toFun := v325187 X n z P i
     map_add' := fun f g => by simp only [v325187, add_div, h1]
     map_smul' := fun c f => by simp only [v325187, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [w030724 k F]

theorem w600473 (hC : w325526) (P : w877358 k F) {m : ℤ} (c : k) {f : F} (hf : P.v494659 m f) :
    P.v494659 m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.w919951 m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.w107207 hC.w633397 hC.w041664 hc]; exact hf)

theorem w230831 (hC : w325526) (X : Frame k F) (n : ℤ) {x P : w877358 k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.v494659 (-(n * X.K P)) f := by
  rw [Frame.R, hC.w335429 k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem w553399 (hC : w325526) (w833363 : w186646) (X : Frame k F) {n : ℤ} (hg : 2 ≤ w236986 k F)
    (hn : 2 ≤ n) (P : w877358 k F) (z : F) (hz : P.v121985 z = 1) : ∃ e, v383891 X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, w004267, -⟩ := w833363 k F X P z hz
  have hDz : X.D z ≠ 0 := X.w489988 hC.w041664 hC.w348956 hC.w302471 P hz
  have w112245 := fun (i : ℤ) (f : F) => (w004267 n i f).trans (h5 i _)
  have w579418 : X.R 1 (-(n • X.K)) = ⊥ := by
    show w169090 k _ = ⊥
    refine hC.w171880 k F _ ?_
    have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    rw [v211053.w763942, v211053.w354840, v211053.w276862, v211053.w276862, hC.w350606 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, v325187 X n z P (w571971 i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.w055158 k F X (n • X.K) {P} fun _ => z ^ w571971 j * X.D z ^ n).mpr (by
    intro q hq
    rw [w579418, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.w848692 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, w112245] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ w571971 j * X.D z ^ n) / X.D z ^ n + z ^ w571971 j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have w639332 : ∀ l < 0, P.v010477 z l (f / X.D z ^ n) = if l = w571971 j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.w335429 k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - w571971 j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, w571971]
        ring
      rw [hE, show -(n * X.K P - w571971 j) = w571971 j - n * X.K P by ring, w112245]
      intro l hl
      rw [w639332 l (by unfold w571971 at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.v010477 z (w571971 i) (f / X.D z ^ n) = _
    rw [w639332 _ (by unfold w571971; omega)]
    by_cases hij : i = j <;> simp [hij, w571971]

theorem v305604 (hC : w325526) (w833363 : w186646) (hL : w089938) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (w877358 k F)} {z : w877358 k F → F} {N : ℕ}
    {e : w877358 k F → ℕ → F} (hl : w076961 d a) (hp : w071360 a D z N) (he : ∀ P ∈ D, v383891 X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    v056009 X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.w335429 k F] at hh ⊢
  have hE : ∀ P : w877358 k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, w237598⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, w004267, -⟩ := w833363 k F X P (z P) hz
    have w112245 := fun (i : ℤ) (f : F) => (w004267 n i f).trans (h5 i _)
    have w800715 := ((hLP P (z P) hz).1 N w237598 (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, w112245] at w800715
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, w112245]
    intro l w308160
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = w571971 j' := ⟨(-l - 1).toNat, by unfold w571971; omega⟩
    obtain ⟨φ, hφ⟩ := w968697 X n (z P) P (w571971 j') h1 h2
    change v325187 X n (z P) P (w571971 j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact w800715 _ (by rw [Finset.mem_range, not_lt] at hj; unfold w571971; omega)
    · have h0 := w230831 hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, w112245] at h0
      rw [show v325187 X n (z P) P (w571971 j') (e x j) = 0 from h0 _ (by unfold w571971; omega), mul_zero]
  · have hz := P.w768506 hC.w477299
    have w148330 := (((hLP P P.v901826 hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.w305260 hC.w633397 hC.w252861 w148330 (P.w479887 hC.w252861 _ _ _ fun x hx =>
      P.w479887 hC.w252861 _ _ _ fun j _ => w600473 hC P _ ?_)
    exact w230831 hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end w409581

theorem w001900 : w709513 := by
  intro hC w833363 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => w409581.w553399 hC w833363 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      v056009 X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine w409581.v305604 hC w833363 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end w439130.w902588.v581810
