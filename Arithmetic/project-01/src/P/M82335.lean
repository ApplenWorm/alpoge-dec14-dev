import P.M47094

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

private def w100584 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  w714333 p K (m + 1) w (c * n / p ^ m)

private def w148758 (p m Γ : ℕ) {κ : Type} (v : v973332 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem w610392 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (w100584 p m c K w) ∧ (1 : S) ∈ w100584 p m c K w 0 ∧
      ∀ a b, w100584 p m c K w a * w100584 p m c K w b ≤ w100584 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := w862524 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [w100584] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [w100584, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def v897839 (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    w100584 p m c K w (Finsupp.weight (w148758 p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem v897839.mono (w862524 : v748001.w800262) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v897839 p m Γ c K w γ a) :
    v897839 p m Γ c K w γ' a := by
  intro j hj I
  refine (w610392 w862524 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem w458345 (γ : ℤ) :
    v897839 p m Γ c K w γ (0 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem w054283 (w862524 : v748001.w800262) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : w130144 p K (m + 1) w D s) :
    v897839 p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((w862524 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ w527694.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem w601455 (w862524 : v748001.w800262) :
    v897839 p m Γ c K w 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  have h := w054283 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) w862524 (by simp) (s := ((1 : ℤ) : WittVector p S)) ((w862524 p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem w965937 (w862524 : v748001.w800262) (hSub : v697191) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, v897839 p m Γ c K w γ (f i)) : v897839 p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨w081924, -, -⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using w458345 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w081924 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem w375384 (w862524 : v748001.w800262) (hSub : v697191) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, v897839 p m Γ c K w (γ i) (f i)) :
    v897839 p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨-, w728137, -⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using w601455 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact w728137 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w526309 (w862524 : v748001.w800262) (hSub : v697191) {γ : ℤ}
    {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v897839 p m Γ c K w γ a) (e : ℕ) :
    v897839 p m Γ c K w (e * γ) (a ^ e) := by
  have h := w375384 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524 hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem w674806 (w862524 : v748001.w800262) (a : κ) :
    v897839 p m Γ c K w (Γ : ℤ) (w317477 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [w317477, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : v973332 fun _ : κ => m + 1,
        Finsupp.weight (w148758 p m Γ) (Finsupp.single v 1) = w148758 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [w148758, sub_self]
    simpa [w100584] using (w862524 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem w762550 (w862524 : v748001.w800262) (hSub : v697191) (d : κ →₀ ℕ) :
    v897839 p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, w317477 p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := w375384 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524 hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => w526309 w862524 hSub (w674806 w862524 i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem w292553 (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : w300491 p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, w130144 p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, w130144 p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    v897839 p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (w317477 p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨w081924, w728137, -⟩ := hSub p m K S ι (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  have hxl : v897839 p m Γ c K w (-1) (WittVector.map (C : S →+* v129527 S fun _ : ι => m + 1) (x l)) := by
    simpa using w054283 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') w862524 (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (w081924 _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine w965937 w862524 hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have w795580 : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have w639332 := w054283 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) w862524 (by push_cast; rfl) ((hg l).2 a)
  refine v897839.mono w862524 ?_ (w728137 _ _ _ _ w639332 (w762550 w862524 hSub a))
  have w860464 : (1 : ℤ) ≤ a.degree := by exact_mod_cast w795580
  have w994983 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem w459997 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : v174850 fun _ : ι => m + 1) (h : v957260 p 1 I ≤ k) :
    (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      v957260 p 1 I * p ^ m := by
    simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h w527694.le

private theorem w829400 {p m : ℕ} {ι : Type} (I : v174850 fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem w122088 (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : w300491 p ι (v129527 S fun _ : κ => m + 1))
    (hy : ∀ l, v897839 p m Γ c K w (-1) (y l)) (Q : w007973 K (m + 1) ι) (hQ : Q ∈ w271546 p _ K 1 k)
    (I : v174850 fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ w100584 p m c K w
      (Finsupp.weight (w148758 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨-, -, w295639⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  have hm := w295639 ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have w795580 : v957260 p 1 I' ≤ k := hQ hI'
  have hw := w459997 I' w795580
  have hw' : Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := w829400 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem w473939 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (w148758 p m Γ) I := by
  simp only [index, w148758, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem w384861 : w063572 := by
  intro w862524 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have w772902 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have w167635 := w292553 (Γ := Γ) (c := (c + k + 2) ^ 4) w862524 hSub (by omega) w772902 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := w122088 w862524 hSub _ w167635 Q hQ I'
  unfold w100584 at hmem
  refine (w862524 p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← w473939 (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w447218 : (((Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have w160013 : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (w447218.trans (mul_le_mul_of_nonneg_right w160013 hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end w439130.w078010
