module
public import P.M29515
public import P.M21827

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w846084
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep w103486 : ι → ℕ} {K : Type} [Field K]

def v926054 (h : ∀ l, w103486 l ≤ dep l) (v : v973332 w103486) : v973332 dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem w899460 (h : ∀ l, w103486 l ≤ dep l) : Function.Injective (v926054 h) :=
  fun _ _ huv => Subtype.ext (Subtype.mk.inj huv)

variable (p) in
def w507814 (h : ∀ l, w103486 l ≤ dep l) : v174850 w103486 →+ v174850 dep :=
  up (v926054 h) fun v => p ^ (dep v.1.1 - w103486 v.1.1)

theorem w540912 (h : ∀ l, w103486 l ≤ dep l) : Function.Injective (w507814 p h) :=
  w581928 (w899460 h) fun _ => (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem w863477 (h : ∀ l, w103486 l ≤ dep l) (a : v174850 w103486) : v957260 p 1 (w507814 p h a) = v957260 p 1 a := by
  refine w720822 (fun ⟨⟨l, j⟩, hj⟩ => ?_) a
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - w103486 l) * (p : ℝ) ^ w103486 l := by
    rw [← pow_add, Nat.sub_add_cancel (h l)]
  simp only [v926054, w269440, Pi.one_apply, one_mul, Nat.cast_pow]
  rw [e, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero))]

def v906890 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : v973332 dep := ⟨(l, 0), h0 l⟩

theorem w465123 (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    v957260 p 1 (up (v906890 h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  rw [v957260, w720822 (w := fun _ : ι => (1 : ℝ)) fun l => ?_]
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    simp
  · simp only [v906890, w269440, Pi.one_apply, one_mul, Nat.cast_pow, zero_add, pow_one]
    rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel (h0 l),
      div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

omit [Fact p.Prime] in
theorem w456006 [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l)
    {S : ℕ} (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧
      (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  have hle : Function.update dep l (dep l - 1) ≤ dep :=
    update_le_iff.2 ⟨Nat.sub_le _ _, fun _ _ => le_rfl⟩
  refine ⟨hle, (le_update_iff (x := fun _ => 1)).2 ⟨by omega, fun j _ => h0 j⟩, ?_⟩
  have hlt : ∑ k, (Function.update dep l (dep l - 1) k - 1) < ∑ k, (dep k - 1) := by
    refine Finset.sum_lt_sum (fun k _ => Nat.sub_le_sub_right (hle k) 1) ⟨l, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]; omega
  omega

theorem w388720 {S : Type} [CommRing S] (i : ι → ℕ) (x y : w300491 p ι S) :
    w300491.v254319 i (x + y) = w300491.v254319 i x + w300491.v254319 i y := by
  funext l
  change (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (x l + y l) = _
  rw [iterate_map_add]; rfl

omit [Fact p.Prime] in
theorem w995281 {A : Type} [CommRing A] (v : v973332 dep) :
    (w317477 p dep A v.1.1).coeff v.1.2 = X v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp [w317477, hj]

variable {h : ∀ l, w103486 l ≤ dep l} {φ : v129527 K w103486 →ₐ[K] v129527 K dep}

theorem w201548 (hφ : ∀ v, φ (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : w300491 p ι S) (Q : v129527 K w103486) :
    ev K dep z (φ Q) = ev K w103486 (w300491.v254319 (fun l => dep l - w103486 l) z) Q := by
  suffices H : (ev K dep z).comp φ = ev K w103486 (w300491.v254319 (fun l => dep l - w103486 l) z) from
    DFunLike.congr_fun H Q
  refine algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, hφ, map_pow, w695311, w300491.v254319, WittVector.iterate_frobenius_coeff]
  rfl

theorem w570359 (R : v129527 K dep) :
    ev K dep (w300491.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K)) R = C R :=
  calc _ = IsScalarTower.toAlgHom K (v129527 K dep) (v129527 (v129527 K dep) dep) (ev K dep (w317477 p dep K) R) :=
        (w968919 _ _ R).symm
    _ = C R := by rw [w323136]; rfl

theorem w595718 [CharP K p] (hφ : ∀ v, φ (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1))
    (Q : v129527 K w103486) {s : Finset (v174850 w103486)} (hs : (w073250 p w103486 K Q).support ⊆ s) :
    w073250 p dep K (φ Q) = ∑ I ∈ s, monomial (w507814 p h I) (φ (D p K I Q)) := by
  have hu : ∀ v : v973332 w103486, ev K w103486 (w300491.v254319 (fun l => dep l - w103486 l) (w317477 p dep (v129527 K dep)))
      (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1) := fun v => by
    rw [w695311, w300491.v254319, WittVector.iterate_frobenius_coeff,
      ← w995281 (p := p) (A := v129527 K dep) (v926054 h v)]
    rfl
  rw [w073250, w201548 hφ, w388720, v393700 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [w821100 hu, ← w201548 hφ, w570359, C_mul_monomial, mul_one]; rfl

theorem v378757 [CharP K p] (hφ : ∀ v, φ (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1))
    (I : v174850 w103486) (Q : v129527 K w103486) : φ (D p K I Q) = D p K (w507814 p h I) (φ Q) := by
  classical
  rw [w258541 (w507814 p h I), w595718 hφ Q (Finset.subset_insert I _), coeff_sum]
  simp only [coeff_monomial, (w540912 h).eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_insert_self, if_true]

theorem w921002 [CharP K p] (hφ : ∀ v, φ (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1))
    {c : ℝ} {Q R : v129527 K w103486} (hR : R ∈ w652669 p c Q) : φ R ∈ w652669 p c (φ Q) := by
  have key : w652669 p c Q ≤ (w652669 p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, v378757 hφ]
    exact w588131 ((w863477 h I).trans_le hI) _
  exact key hR

theorem w303945 [Finite ι] (hφ : ∀ v, φ (X v) = X (v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1))
    {R : v129527 K dep} {γ : ℝ} (hγ : R ∈ w548977 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : v973332 dep, w103486 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : v973332 dep, p ^ (dep w.1.1 - w103486 w.1.1) ∣ b w) :
    ∃ Q ∈ w548977 p w103486 K 1 γ, φ Q = R := by
  have hpre : ∀ b ∈ R.support,
      ∃ a, up (v926054 h) (fun v : v973332 w103486 => p ^ (dep v.1.1 - w103486 v.1.1)) a = b := fun b hb =>
    w538312 (w899460 h) (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩))
      fun v => hd b hb (v926054 h v)
  obtain ⟨Q, hQ, hs⟩ := w767608 hφ hpre
  exact ⟨Q, w423200.2 fun a ha => (w863477 h a).symm.trans (w423200.1 hγ _ (hs a ha)), hQ⟩

end w357961.w560388.w846893.w846084
