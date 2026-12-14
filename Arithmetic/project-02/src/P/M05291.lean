import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section w549241
open AlgebraicGeometry CategoryTheory Topology

lemma w997736 {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : w784698 z f) (hg : w784698 z g) : w784698 z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma w346283 {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : w784698 z f) (n : ℕ) : w784698 z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma w143652 {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma w843174 {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have w924030 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ w924030)]

theorem w270813 (hU : w246068) : w730643 := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have w718637 : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' w083152 w180094 w345727 using w718637
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, w784698 z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, w858904, w194282, w328037⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | w784698 z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | w784698 z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (w194282.inter hUo)⟩,
      ⟨⟨hO y, w180094 y⟩, w328037, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : w784698 z (c y / c z) := w858904 hz.2.1
    rw [w843174 (s y) (c y) (c z) (m y) h1.1]
    exact w997736 hz.2.2 (w346283 h1 _)
  choose W w072924 w214008 hWV w527015 using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (w072924 y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, w214008 _⟩, hWV _, w083152 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [w143652 (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (w345727 _ hz)) _
    · rw [w143652 (hm _) hi]
      exact w346283 (w527015 _ z hz) _

end w549241

theorem w370629 : w463023 := by
  intro _ hU
  exact w270813 hU

end w439130.w285463.v861911
