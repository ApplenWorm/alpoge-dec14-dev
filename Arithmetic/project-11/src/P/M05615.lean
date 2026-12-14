import P.M69338

open scoped BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem w470839 (m : ℕ) :
    w223043 (φ := φ) (s := s) p n k τ (Finsupp.single (w727109 n hn) m) = m := by
  rw [w223043, Finsupp.weight_single]
  simp [w727109, w189267, w931646]

omit [Fact p.Prime] in
private theorem w620521 (a b : v174850 (fun _ : w443265 ι φ s => n)) :
    w223043 p n k τ (a + b) = w223043 p n k τ a + w223043 p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem w343736 (N : ℕ) (F : v129527 K (fun _ : w443265 ι φ s => n))
    {S : Finset (v174850 (fun _ : w443265 ι φ s => n))} (hS : F.support ⊆ S) :
    w746791 p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (w727109 n hn) (N - w223043 p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem w505019 (N : ℕ) (F G : v129527 K (fun _ : w443265 ι φ s => n)) :
    w746791 p K n k hn τ N (F + G) =
      w746791 p K n k hn τ N F + w746791 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [w343736 N _ hS,
    w343736 N F Finset.subset_union_left,
    w343736 N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem w860489 (N : ℕ) (c : K) (F : v129527 K (fun _ : w443265 ι φ s => n)) :
    w746791 p K n k hn τ N (c • F) = c • w746791 p K n k hn τ N F := by
  rw [w343736 N _ support_smul, w746791, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def w480644 (N : ℕ) :
    v129527 K (fun _ : w443265 ι φ s => n) →ₗ[K] v129527 K (fun _ : w443265 ι φ s => n) where
  toFun := w746791 p K n k hn τ N
  map_add' := w505019 N
  map_smul' := w860489 N

omit [Fact p.Prime] in
private theorem w305600 {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → v129527 K (fun _ : w443265 ι φ s => n)) :
    w746791 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, w746791 p K n k hn τ N (f i) :=
  map_sum (w480644 (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem w762614 (N : ℕ) (b : v174850 (fun _ : w443265 ι φ s => n)) (c : K) :
    w746791 p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (w727109 n hn) (N - w223043 p n k τ b)) c := by
  classical
  rw [w343736 N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem w315329 (N : ℕ) (F : v129527 K (fun _ : w443265 ι φ s => n))
    {S : Set (v174850 (fun _ : w443265 ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (w727109 n hn) (N - w223043 p n k τ a) ∈ S) :
    w746791 p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem w893848 {N : ℕ}
    {F : v129527 K (fun _ : w443265 ι φ s => n)} (hF : F ∈ w603586 p K n k τ N)
    {a : v174850 (fun _ : w443265 ι φ s => n)} (ha : a ∈ F.support) :
    w223043 p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem w009251 {N N' : ℕ} {F G : v129527 K (fun _ : w443265 ι φ s => n)}
    (hF : F ∈ w603586 p K n k τ N) (hG : G ∈ w603586 p K n k τ N') :
    w746791 p K n k hn τ (N + N') (F * G) =
      w746791 p K n k hn τ N F * w746791 p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, w343736 N F subset_rfl,
    w343736 N' G subset_rfl, Finset.sum_mul_sum, w305600]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w305600]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [w762614]
  have := w893848 hF ha
  have := w893848 hG hb
  rw [monomial_mul_monomial, w620521,
    show N + N' - (w223043 p n k τ a + w223043 p n k τ b) =
      (N - w223043 p n k τ a) + (N' - w223043 p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem w783712 (N : ℕ) :
    w746791 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (w727109 n hn) ^ N := by
  rw [← C_1, C_apply, w762614, X_pow_eq_monomial]
  simp [w223043]

omit [Fact p.Prime] in
theorem w963012 {N : ℕ} {F : v129527 K (fun _ : w443265 ι φ s => n)}
    (hF : F ∈ w603586 p K n k τ N) :
    w746791 p K n k hn τ N F ∈ w128963 p K n k τ N := by
  refine w315329 N F fun a ha => ?_
  have := w893848 hF ha
  simp only [Set.mem_ofPred_eq, w620521, w470839]
  omega

private theorem w157840 (ω : w443265 ι φ s → ℝ)
    (a : v174850 (fun _ : w443265 ι φ s => n)) (m : ℕ) :
    v957260 p ω (a + Finsupp.single (w727109 n hn) m) =
      v957260 p ω a + m * (ω w189267 / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have w672845 : w269440 p (w727109 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [w269440, w727109, zero_add, pow_one, hpn]
    field_simp
  rw [v957260, v957260, map_add, Finsupp.weight_single, nsmul_eq_mul, w672845, mul_one_div]
  rfl

theorem w663775 {N : ℕ} {F : v129527 K (fun _ : w443265 ι φ s => n)} {d : ℝ}
    (hF : F ∈ w271546 p _ K 1 d) :
    w746791 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine w315329 N F fun a ha => ?_
  have h1 : v957260 p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - w223043 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, w157840, Pi.one_apply, mul_one_div]
  gcongr

theorem w401781 {N : ℕ} {F : v129527 K (fun _ : w443265 ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ w271546 p _ K (w404526 (ι := ι) (φ := φ) (s := s)) d) :
    w746791 p K n k hn τ N F ∈ w271546 p _ K w404526 d := by
  refine w315329 N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, w157840]
  simpa [w404526, w189267] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem w696111 (l : w443265 ι φ s) :
    w629505 n k τ l = w931646 n k τ l := by
  rcases l with l | _ | _ <;> simp [w629505, w931646]

private theorem w241926 (a : v174850 (fun _ : w443265 ι φ s => n)) :
    v957260 p (w629505 n k τ) a = (w223043 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [v957260, w223043, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [w269440, w696111, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem w638860 (E : ℕ) (F : v129527 K (fun _ : w443265 ι φ s => n)) :
    F ∈ w271546 p _ K (w629505 n k τ) E ↔ F ∈ w603586 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have w181343 : {a : v174850 (fun _ : w443265 ι φ s => n) | v957260 p (w629505 n k τ) a ≤ E} =
      {a | w223043 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, w241926, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [w271546, w603586, w181343]

omit [Fact p.Prime] in
private theorem w394705 (e : v174850 (fun _ : w443265 ι φ s => n))
    (he : e (w727109 n hn) = 0) (m : ℕ) (c : K) :
    w295700 K n hn (monomial (e + Finsupp.single (w727109 n hn) m) c) = monomial e c := by
  have h1 : w295700 K n hn (X (w727109 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [w295700]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, w295700, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v w573381 => ?_
  have : v ≠ w727109 n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp w573381 he
  simp [this]

omit [Fact p.Prime] in
theorem w970655 {N : ℕ} {G : v129527 K (fun _ : w443265 ι φ s => n)}
    (hG : G ∈ w128963 p K n k τ N) :
    w746791 p K n k hn τ N (w295700 K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, w305600]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : w223043 p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (w727109 n hn) b
  rw [← hsplit, w620521, w470839] at hw
  conv_lhs => rw [← hsplit]
  rw [w394705 _ Finsupp.erase_same, w762614,
    show N - w223043 p n k τ (b.erase (w727109 n hn)) = b (w727109 n hn) by omega,
    hsplit]

end

end w403962.w089526
