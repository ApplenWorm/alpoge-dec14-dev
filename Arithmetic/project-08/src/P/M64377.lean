import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem w689686 (m : ℕ) :
    w544844 (φ := φ) (s := s) p n k τ (Finsupp.single (v356603 n hn) m) = m := by
  unfold w544844
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [v356603, w568198, w562748]

theorem w380653 (a b : v174850 (fun _ : w056039 ι φ s => n)) :
    w544844 p n k τ (a + b) = w544844 p n k τ a + w544844 p n k τ b := by
  unfold w544844
  exact map_add _ a b

theorem w981591 (F : v129527 K (fun _ : w056039 ι φ s => n)) (S : Finset (v174850 (fun _ : w056039 ι φ s => n)))
    (hS : F.support ⊆ S) :
    w904492 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) (F.coeff a) := by
  unfold w904492
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem w588248 (F G : v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (F + G) = w904492 p K n k hn τ N F + w904492 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [w981591 p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    w981591 p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    w981591 p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem w028274 (c : K) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (c • F) = c • w904492 p K n k hn τ N F := by
  rw [w981591 p K n k hn τ N (c • F) F.support support_smul, w904492, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def w904492.v335044 : v129527 K (fun _ : w056039 ι φ s => n) →ₗ[K] v129527 K (fun _ : w056039 ι φ s => n) where
  toFun := w904492 p K n k hn τ N
  map_add' := w588248 p K n k hn τ N
  map_smul' := w028274 p K n k hn τ N

theorem w595468 {α : Type*} (S : Finset α) (f : α → v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, w904492 p K n k hn τ N (f i) :=
  map_sum (w904492.v335044 p K n k hn τ N) f S

theorem w000143 (b : v174850 (fun _ : w056039 ι φ s => n)) (c : K) :
    w904492 p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (v356603 n hn) (N - w544844 p n k τ b)) c := by
  classical
  rw [w981591 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem w323204 (F : v129527 K (fun _ : w056039 ι φ s => n)) (S : Set (v174850 (fun _ : w056039 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a) ∈ S) :
    w904492 p K n k hn τ N F ∈ restrictSupport K S := by
  unfold w904492
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem w692740 {F : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N)
    {a : v174850 (fun _ : w056039 ι φ s => n)} (ha : a ∈ F.support) : w544844 p n k τ a ≤ N := by
  unfold w713174 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem w712910 (N' : ℕ) {F G : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N)
    (hG : G ∈ w713174 p K n k τ N') :
    w904492 p K n k hn τ (N + N') (F * G) = w904492 p K n k hn τ N F * w904492 p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, w981591 p K n k hn τ N F F.support subset_rfl,
    w981591 p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [w595468, w000143]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := w692740 p K n k τ N hF ha
  have h2 := w692740 p K n k τ N' hG hb
  rw [monomial_mul, w380653,
    show N + N' - (w544844 p n k τ a + w544844 p n k τ b) = (N - w544844 p n k τ a) + (N' - w544844 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem w118094 : w904492 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (v356603 n hn) ^ N := by
  rw [← C_1, C_apply, w000143, X_pow_eq_monomial]
  congr 1
  simp [w544844]

theorem w986761 {F : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N) :
    w904492 p K n k hn τ N F ∈ w067364 p K n k τ N := by
  unfold w067364
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  show w544844 p n k τ (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) = N
  rw [w380653, w689686]
  have := w692740 p K n k τ N hF ha
  omega

theorem w838944 (ω : w056039 ι φ s → ℝ) (a : v174850 (fun _ : w056039 ι φ s => n)) (m : ℕ) :
    v957260 p ω (a + Finsupp.single (v356603 n hn) m) = v957260 p ω a + m * (ω w568198 * w269440 p (v356603 (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold v957260
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem w630300 : w269440 p (v356603 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [w269440, v356603, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem w453763 {F : v129527 K (fun _ : w056039 ι φ s => n)} (d : ℝ) (hF : F ∈ w271546 p _ K 1 d) :
    w904492 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold w271546 at hF ⊢
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  have h1 : v957260 p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show v957260 p 1 (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [w838944, w630300 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - w544844 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - w544844 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem w732742 {F : v129527 K (fun _ : w056039 ι φ s => n)} (d : ℝ)
    (hF : F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d) :
    w904492 p K n k hn τ N F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d := by
  unfold w271546 at hF ⊢
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  have h1 : v957260 p w077719 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show v957260 p w077719 (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) ≤ d
  have h0 : w077719 (ι := ι) (φ := φ) (s := s) w568198 = 0 := rfl
  rw [w838944, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem w250995 (a : v174850 (fun _ : w056039 ι φ s => n)) :
    v957260 p (w183838 n k τ) a = (w544844 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [v957260, w544844, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : w183838 n k τ l = (w562748 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [w183838, w562748]
  simp only [w269440, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem w065528 (F : v129527 K (fun _ : w056039 ι φ s => n)) (E : ℕ) :
    F ∈ w271546 p _ K (w183838 n k τ) E ↔ F ∈ w713174 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have w181343 : {a : v174850 (fun _ : w056039 ι φ s => n) | v957260 p (w183838 n k τ) a ≤ (E : ℝ)} =
      {a | w544844 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, w250995 p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold w271546 w713174
  rw [w181343]

theorem w355589 (e : v174850 (fun _ : w056039 ι φ s => n)) (he : e (v356603 n hn) = 0) (m : ℕ) (c : K) :
    w754557 K n hn (monomial (e + Finsupp.single (v356603 n hn) m) c) = monomial e c := by
  have h1 : w754557 K n hn (X (v356603 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [w754557]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold w754557
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v w573381 => ?_
  have hv' : v ≠ v356603 n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp w573381) he
  simp [hv']

theorem w937722 {G : v129527 K (fun _ : w056039 ι φ s => n)} (hG : G ∈ w067364 p K n k τ N) :
    w904492 p K n k hn τ N (w754557 K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, w544844 p n k τ b = N := fun b hb => by
    unfold w067364 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, w595468]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := w380653 p n k τ (b.erase (v356603 n hn)) (Finsupp.single (v356603 n hn) (b (v356603 n hn)))
  rw [Finsupp.erase_add_single, w689686, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (v356603 n hn) + Finsupp.single (v356603 n hn) (b (v356603 n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [w355589 K n hn _ Finsupp.erase_same, w000143,
    show N - w544844 p n k τ (b.erase (v356603 n hn)) = b (v356603 n hn) by omega]

end

theorem w929246 : w737806 := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
    fun hG => ?_⟩
  · exact w712910 p K n k hn τ N N' hF hG
  · exact w118094 p K n k hn τ N'
  · exact w588248 p K n k hn τ N F G
  · exact w028274 p K n k hn τ N c F
  · exact w986761 p K n k hn τ N hF
  · exact w453763 p K n k hn τ N d hF
  · exact w732742 p K n k hn τ N d hF
  · exact w065528 p K n k hn τ F E
  · exact w937722 p K n k hn τ N hG

end w439130.E.w735106
