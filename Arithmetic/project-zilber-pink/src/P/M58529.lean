module
public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

namespace w977985

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev w477323 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (w935068 g M) L) : (Fin g → ℂ) → ℂ :=
  w029429 i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev w130615 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  w692027 i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem w902085 (P Q : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w477323 i τ (P * Q) z = w477323 i τ P z * w477323 i τ Q z := by
  simp [w477323, w029429, MvPolynomial.eval₂_mul]

theorem w498385 (P Q : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w477323 i τ (P + Q) z = w477323 i τ P z + w477323 i τ Q z := by
  simp [w477323, w029429, MvPolynomial.eval₂_add]

theorem w318223 (hρ : w099430 L i τ M F ρ)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    w477323 i τ P z = 0 := by
  have hP : P ∈ w798904 L i τ M := by
    rw [← show RingHom.ker ρ = w798904 L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [w477323, w029429, Equiv.refl_apply, one_mul]
  rw [show (fun c => w304546 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => w304546 M τ z c) from rfl, ← h2]
  simpa using h1

theorem w615914
    (hθ : ∀ c, Differentiable ℂ fun z => w304546 M τ z c)
    (P : MvPolynomial (w935068 g M) L) : Differentiable ℂ (w477323 i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : w477323 i τ (MvPolynomial.C a : MvPolynomial (w935068 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [w029429]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : w477323 i τ (p + q) = fun z => w477323 i τ p z + w477323 i τ q z :=
      funext fun z => w498385 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : w477323 i τ (p * MvPolynomial.X c) =
        fun z => w477323 i τ p z * w304546 M τ z c := by
      funext z
      rw [w902085]
      simp [w477323, w029429]
    rw [this]
    exact hp.mul (hθ c)

theorem w137020 {hM : 0 < M} (k : w508860 hM ρ) :
    ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure w192698 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) : Prop where
  cone : w099430 L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => w304546 M τ z c
  w720348 : ∀ Q, Q ∉ w798904 L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q ≠ 0

def w725946 (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, w918091, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 w918091,
      Set.inter_subset_inter hs ht⟩

theorem w882264 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in w725946 g, p z) :
    ∀ᶠ z in w725946 g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem w290909 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in w725946 g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem w794206 (hS : w192698 i τ ρ)
    {Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in w725946 g, w477323 i τ Q z ≠ 0 := by
  have hrel : Q ∉ w798904 L i τ M := by
    rw [← show RingHom.ker ρ = w798904 L i τ M from hS.cone]
    exact hQ
  have hae := hS.w720348 Q hrel
  have heq : ∀ z, w477323 i τ Q z =
      MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q := fun z => by
    simp [w477323, w029429]
  refine ⟨{z | w477323 i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (w615914 hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem w300931 (hS : w192698 i τ ρ) {k : F}
    {P Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in w725946 g, w477323 i τ Q z ≠ 0 ∧
      w130615 i τ ρ k z = w477323 i τ P z / w477323 i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, w130615 i τ ρ k z =
      w477323 i τ hex.choose.1 z / w477323 i τ hex.choose.2 z := by
    intro z
    simp only [w130615, w692027]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, w477323 i τ hex.choose.1 z * w477323 i τ Q z =
      w477323 i τ P z * w477323 i τ hex.choose.2 z := by
    intro z
    have h0 := w318223 hS.cone hρ z
    rw [← w902085, ← w902085]
    rw [← sub_eq_zero]
    simpa [w477323, w029429, MvPolynomial.eval₂_sub] using h0
  filter_upwards [w794206 hS hQ, w794206 hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev w912755 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : w508860 hM ρ) : (Fin g → ℂ) → ℂ :=
  w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem w744533 (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w477323 i τ (-P) z = -w477323 i τ P z := by
  simp [w477323, w029429, MvPolynomial.eval₂_neg]

theorem w273468 (l : L) (z : Fin g → ℂ) :
    w477323 i τ (MvPolynomial.C l : MvPolynomial (w935068 g M) L) z = i l := by
  simp [w477323, w029429]

theorem w051883 (hS : w192698 i τ ρ) (a b : w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ (a + b) z = w912755 i τ a z + w912755 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := w137020 a
  obtain ⟨P', Q', hQ', hb⟩ := w137020 b
  have w038899 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : w508860 hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [w300931 hS hQ ha, w300931 hS hQ' hb,
    w300931 hS w038899 hab] with z h1 h2 h3
  change w130615 i τ ρ _ z = w130615 i τ ρ _ z + w130615 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, w498385, w902085, w902085, w902085]
  have := h1.1
  have := h2.1
  field_simp

theorem w518967 (hS : w192698 i τ ρ) (a b : w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ (a * b) z = w912755 i τ a z * w912755 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := w137020 a
  obtain ⟨P', Q', hQ', hb⟩ := w137020 b
  have w038899 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : w508860 hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [w300931 hS hQ ha, w300931 hS hQ' hb,
    w300931 hS w038899 hab] with z h1 h2 h3
  change w130615 i τ ρ _ z = w130615 i τ ρ _ z * w130615 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, w902085, w902085, mul_div_mul_comm]

theorem w205783 (hS : w192698 i τ ρ) (a : w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ (-a) z = -w912755 i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := w137020 a
  have hna : ((-a : w508860 hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [w300931 hS hQ ha, w300931 hS hQ hna] with z h1 h2
  change w130615 i τ ρ _ z = -w130615 i τ ρ _ z
  rw [h1.2, h2.2, w744533, neg_div]

theorem w310312 (hS : w192698 i τ ρ) (a : w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ a⁻¹ z = (w912755 i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := w137020 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : w508860    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have w754179 : ρ (1 : MvPolynomial (w935068 g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [w300931       hS w754179 ha', w300931 hS w754179 hia] with z h1 h2
    change w130615 i τ ρ _ z =    (w130615 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [w477323, w029429]
  · have hia : ((a⁻¹ : w508860 hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [w300931 hS hQ ha, w300931 hS hP hia] with z h1 h2
    change w130615 i τ ρ _ z = (w130615 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem w784208 (hS : w192698 i τ ρ) (l : L) :
    ∀ᶠ z in w725946 g,
      w912755 i τ (algebraMap L (w508860 hM ρ) l) z = i l := by
  have w754179 : ρ (1 : MvPolynomial (w935068 g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (w508860 hM ρ) l : w508860 hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [w300931 hS w754179 hl] with z h1
  change w130615 i τ ρ _ z = _
  rw [h1.2, w273468]
  simp [w477323, w029429]

theorem w045374 (hS : w192698 i τ ρ) {a : w508860 hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in w725946 g, w912755 i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := w137020 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [w300931 hS hQ hPQ, w794206 hS hP] with z h1 h2
  change w130615 i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem w690907 (hS : w192698 i τ ρ) (a : w508860 hM ρ) :
    ∀ᶠ z in w725946 g, DifferentiableAt ℂ (w912755 i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := w137020 a
  filter_upwards [w882264 (w300931 hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => w477323 i τ P w * (w477323 i τ Q w)⁻¹) z :=
    ((w615914 hS.differentiable P) z).mul
      (((w615914 hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change w130615 i τ ρ _ w = w477323 i τ P w * (w477323 i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem w462716 (hS : w192698 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, w912755 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [w784208 (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, w051883 hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem w135407 (hS : w192698 i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → w508860 hM ρ) :
    ∀ᶠ z in w725946 g, w912755 i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, w912755 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [w784208 (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, w518967 hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem w058991 (hS : w192698 i τ ρ) (a : w508860 hM ρ) (n : ℕ) :
    ∀ᶠ z in w725946 g, w912755 i τ (a ^ n) z = w912755 i τ a z ^ n := by
  filter_upwards [w135407 hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem w398211 (hS : w192698 i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (w508860 hM ρ)) :
    ∀ᶠ z in w725946 g,
      w912755 i τ A.det z = (Matrix.of fun j k => w912755 i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in w725946 g, ∀ σ : Equiv.Perm (Fin n),
      w912755 i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, w912755 i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [w135407 hS Finset.univ (fun j => A (σ j) j),
      w205783 hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, w462716 hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end w977985

end w439130.w611278
