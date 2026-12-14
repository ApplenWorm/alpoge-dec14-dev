module
public import P.M81451

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w579700
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open w439130.w966260.Core (w647678)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def w297750 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : w300491 p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def w819356 (K σ : Type) [Field K] (r' r : ℕ) :
    w300491 p (σ ⊕ Fin r) (v129527 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => w317477 p _ K (.inl l)

def w459249 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (v129527 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => w317477 p _ K (.inr la)

def w995421 (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : w007973 K (m + 1) (σ ⊕ Fin r))
    (I : v174850 fun _ : Fin r' ⊕ Fin r => m + 1) :
    v129527 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (v957874 p m (w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r))
    (v804236 p m w (shift p m (w819356 K σ r' r) Q))).coeff I

lemma w685875 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : w007973 K (m + 1) (σ ⊕ Fin r)) (I : v174850 fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : w300491 p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (w995421 (p := p) (m := m) K σ r' r w Q I) =
      (v957874 p m (w297750 x ν) (v804236 p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((w317477 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (w317477 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : v973332 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [w357961.w560388.w846893.w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact w357961.w560388.w846893.w695311 (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r) l k)) =
      w297750 x ν := by
    funext l k
    rcases k with a | k
    · simp only [w297750, Sum.elim_inl, w819356, w459249, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [w297750, Sum.elim_inr, w819356, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (w300491.map (φ : _ →+* Ω) (w819356 (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine w673077 (fun l j hj => ?_) Q
    simp only [w300491.map, w819356, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (w995421 (p := p) (m := m) K σ r' r w Q I) =
      ((v957874 p m (w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r))
        (v804236 p m w (shift p m (w819356 K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, w049934, w966602, w353929 φ, hshift, hcols]

lemma w159426 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : v129527 K dep} (hf : f ∈ w271546 p dep K 1 γ) : f ∈ w271546 p dep K 1 γ' := by
  rw [w606670] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma w166256 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    0 ≤ v957260 p (1 : ι → ℝ) a := by
  rw [v957260, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, w269440, nsmul_eq_mul]
    positivity

lemma w860551 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  rw [w606670]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : v129527 K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [v957260]

lemma w256765 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : v129527 K dep}
    (hf : f ∈ w271546 p dep K 1 γ) (n : ℕ) : f ^ n ∈ w271546 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using w860551
  | succ n ih =>
    rw [pow_succ]
    have := w294710 ih hf
    convert this using 2
    push_cast
    ring

lemma w265931 {ι K : Type} [CommRing K] (v : v973332 fun _ : ι => m + 1)
    (w573381 : v.1.2 = 0) : (X v : v129527 K fun _ : ι => m + 1) ∈ w271546 p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [w606670]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, w269440, w573381,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma w427623 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : v129527 (v129527 K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ w271546 p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ w271546 p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ w271546 p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => w294710 (hF _) (hG _)

lemma w788901 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : v129527 (v129527 K dep) fun _ : κ => m + 1).coeff b ∈ w271546 p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact w860551
  · exact Submodule.zero_mem _

lemma w990949 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : v129527 (v129527 K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ w271546 p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ w271546 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using w788901 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := w427623 ih hF b
    convert this using 2
    push_cast
    ring

lemma w117325 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → v129527 (v129527 K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ w271546 p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ w271546 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w788901 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w427623 (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma w338730 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : v129527 K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ w271546 p _ K 1 γ) :
    ev K _ (w819356 (p := p) (m := m) K σ r' r) f ∈ w271546 p _ K 1 γ := by
  let φ : (v973332 fun _ : σ ⊕ Fin r => m + 1) →
      v973332 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (w819356 (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (w819356 (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [w357961.w560388.w846893.w695311, rename_X]
      simp only [w819356, w357961.w560388.w846893.w317477, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, w606670]
  rw [w606670] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma w040578 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : v129527 K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, w731930 p b l ≤ (d + 1) * p ^ m)
    (a : v174850 fun _ : ι => m + 1) :
    w357961.w560388.w846893.D p K a Q ∈
      w271546 p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - v957260 p 1 a) := by
  rw [w606670]
  intro c hc
  obtain ⟨b, hb, w895881⟩ := w166669 hc
  rw [w723958, w723958]
  have hsum : ∑ i, w731930 p b i = ∑ i, w731930 p c i + ∑ i, w731930 p a i := by
    rw [w895881]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, w731930 p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (w731930 p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, w731930 p c i : ℕ) : ℝ) + ((∑ i, w731930 p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma w820511 {ι K : Type} [Field K] (i : ι) :
    (w317477 p (fun _ : ι => m + 1) K i).coeff 0 ∈ w271546 p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (w317477 p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [w357961.w560388.w846893.w317477, WittVector.coeff_mk]
  rw [this]
  exact w265931 _ rfl

lemma w836506 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r) l k ∈
      w271546 p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := w294710 (w820511 (p := p) (m := m) (K := K) (Sum.inl l))
      (w820511 (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine w159426 (le_of_eq ?_) this
    ring
  · simp only [w297750, Sum.elim_inr]
    split_ifs
    · refine w159426 ?_ (w820511 (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma w658961 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : v129527 K dep}
    (hc : c ∈ w271546 p dep K 1 γ) (w : v973332 fun _ : κ => m + 1) (b : v174850 fun _ : κ => m + 1) :
    (C c * X w : v129527 (v129527 K dep) fun _ : κ => m + 1).coeff b ∈ w271546 p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma w279562 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : v973332 fun _ : σ ⊕ Fin r => m + 1) (b : v174850 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : v129527 _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      w271546 p _ K 1 (2 * w269440 p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => w658961 ?_ _ _
  refine w159426 (le_of_eq ?_) (w256765 (w836506 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma w695539 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : v129527 (v129527 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ w271546 p _ K 1 (θ - v957260 p 1 a)) (w795580 : ∀ a ∈ F.support, v957260 p 1 a ≤ θ)
    (I : v174850 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (v957874 p m (w297750 (w819356 (p := p) (m := m) K σ r' r) (w459249 K σ r' r))
      F).coeff I ∈
      w271546 p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [v957874, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have w728137 := w117325 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * w269440 p v))
    (fun v _ => w990949 (w279562 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : v129527 _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      w271546 p _ K 1 (θ - v957260 p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := w427623 hC w728137 I
  refine w159426 ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * w269440 p v) = 2 * v957260 p 1 a := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := w795580 a ha
  linarith

lemma w588669 {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : w007973 K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, w731930 p a l ≤ (D + 1) * p ^ m)
    (I : v174850 fun _ : Fin r' ⊕ Fin r => m + 1) :
    w995421 (p := p) (m := m) K σ r' r w Q I ∈
      w271546 p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have w965683 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (v804236 p m w (shift p m (w819356 (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      w271546 p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - v957260 p 1 a) := by
    intro a
    rw [v804236, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [w307439]
      exact w338730 (w040578 D Q hQ a)
    · exact Submodule.zero_mem _
  have w795580 : ∀ a ∈ (v804236 p m w (shift p m (w819356 (p := p) (m := m) K σ r' r) Q)).support,
      v957260 p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have w713276 := mem_support_iff.mp ha
    have h := hF a
    rw [w606670] at h
    obtain ⟨c, hc⟩ : ((v804236 p m w (shift p m (w819356 (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => w713276 (support_eq_empty.mp h)
    have := h c hc
    have := w166256 (p := p) c
    linarith
  refine w159426 ?_ (w695539 _ hF w795580 I)
  push_cast
  push_cast at w965683
  linarith

lemma w405206 {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : v129527 S fun _ : ι => m + 1) :
    v957874 p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : v957874 p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [v957874, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma w203243 (hInv : v922250) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : w007973 K (m + 1) (σ ⊕ Fin r)) (x : w300491 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : w652623 p m w (shift p m x Q)) (w721173 : w605237 p m K x fun l k => (x l).coeff 0 * A l k)
    (w477261 : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : v804236 p m w (shift p m x Q) ≠ 0) :
    v957874 p m (w297750 x ν) (v804236 p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose w128421 w518684 w917417 using fun l' : σ ⊕ Fin r => w477261 fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let w145145 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => w518684 l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * w518684 l' a - ∑ k', A (.inr k) k' * w128421 l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => w128421 l' k
  have w920414 : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, w297750 x ν l a * w145145 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := w917417 l' s
      have hx0 := hx (.inl s)
      simp only [w297750, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w145145, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * w518684 l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * w128421 l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * w128421 l' k + ∑ a, (ν (.inl s, a)).coeff 0 * w518684 l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [w297750, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w145145, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    w721173 Ω (fun l l' => ∑ a, w297750 x ν l a * w145145 a l') b
  have w990265 : (fun l a => ∑ a', w297750 x ν l a' * w145145 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (w920414 l a).symm
  rw [w990265, Algebra.algebraMap_self, MvPolynomial.map_id, w405206, ← w168307, hT, map_zero] at key
  exact key
end Section

end w439130.V.v817492.w579700
