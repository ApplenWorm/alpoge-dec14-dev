module
public import P.M43982

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w453764

section w290419
variable {σ K : Type} [CommRing K]

def w112626 (w : σ → ℕ) : w548559.w560912 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end w290419

theorem w911650 {S : Type} [CommRing S] (Φ : w548559.w560912 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem w656207 {S τ : Type} [CommRing S] (Φ : w548559.w560912 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ} {K : Type} [CommRing K]

theorem w860551 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : v129527 K dep} (h : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem w584432 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → v129527 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ w271546 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ w271546 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860551 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact w294710 (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem w975539 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) (a : v174850 dep) :
    v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w269440, w578199, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem w560351 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : w300491 p ι (v129527 K w103486))
    (hx : ∀ v : v973332 dep, (x v.1.1).coeff v.1.2 ∈ w271546 p w103486 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : v174850 dep) : ev K dep x (monomial a 1) ∈ w271546 p w103486 K ω' (Λ * v957260 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, w975539 w578199, Finset.mul_sum]
  refine w584432 _ _ _ fun v _ => ?_
  convert w539713 (hx v) (a v) using 2
  ring

theorem w435199 {m : ℕ} (w578199 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : w300491 p ι (v129527 K w103486))
    (hx : ∀ v : v973332 dep, (x v.1.1).coeff v.1.2 ∈ w271546 p w103486 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 γ) : ev K dep x Q ∈ w271546 p w103486 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (w579604 (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (w560351 w578199 x hx a))

end degrees

section w960936
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev w646525 : Type := v973332 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def w479713 : w646525 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def w695577 : w646525 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def w291047 (j₀ : Fin 5) : WittVector p (MvPolynomial (w646525 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def w498630 : WittVector p (MvPolynomial (w646525 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def w088814 (c' : WittVector p K) (j₀ : Fin 5) : w300491 p (Fin 2) (MvPolynomial (w646525 m) K) :=
  ![0, WittVector.map C c' * w291047 p K m j₀ * w498630 p K m]

def w156835 (r : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (w : WittVector p (v129527 K (w049505 r m))) :
    MvPolynomial (w646525 m) K →ₐ[K] v129527 K (w049505 r m) :=
  aeval (Sum.elim (fun v => (w479220 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem w970195 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (w112626 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem w453599 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (w112626 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem w292141 {w : w646525 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (w473490 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : w548559.w265716 (w112626 w) 1 m (w088814 p K m c' j₀ l) := by
  have hc : w548559.w265716 (w112626 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact w970195 w _
  have hr : w548559.w265716 (w112626 (K := K) w) a m (w291047 p K m j₀) := fun j hj => by
    simp only [w291047, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact w453599 w _
  have hw : w548559.w265716 (w112626 (K := K) w) b m (w498630 p K m) := fun j hj => by
    simp only [w498630, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← w473490 j]
    exact w453599 w _
  fin_cases l
  · exact w548559.w265716.v665726
  · exact ((hc.mul hr).mul hw).v712382 (by rw [zero_add, hab])

end w960936

section w156835
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem w119584 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (w300491.map (w156835 p K m r ρ w : MvPolynomial (w646525 m) K →+* v129527 K (w049505 r m)) (w088814 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m))) l) := by
  fin_cases l
  · simp [w300491.map, w088814]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * w291047 p K m j₀ * w498630 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * w479220 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine w548559.w763967.2 fun j hj => ?_
    · simp [w156835]
    · simp only [w291047, w156835, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [w498630, w156835, hj]

theorem w486519 (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m)))
        (monomial I 1) =
      w156835 p K m r ρ w (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)) := by
  rw [w968919, w480998 (fun l => (w119584 l).symm)]

theorem w896322 {w' : w646525 m → ℕ} (w059894 : ∀ l, w548559.w265716 (w112626 (K := K) w') 1 m (w088814 p K m c' j₀ l))
    (I : v174850 (w158898 2 (m + 1))) :
    ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1) ∈
      (w112626 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact w656207 _ _ _ _ fun v _ => w911650 _ (w059894 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem w743196 {w' : w646525 m → ℕ} (w059894 : ∀ l, w548559.w265716 (w112626 (K := K) w') 1 m (w088814 p K m c' j₀ l))
    (I : v174850 (w158898 2 (m + 1))) {d : w646525 m →₀ ℕ}
    (hd : d ∈ (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = v957260 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (w896322 w059894 I d hd)
  push_cast at h
  rw [h, w975539 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w156835

section w982453
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)}
  {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def w511500 (d : w646525 m →₀ ℕ) : v174850 (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem w909377 (d : w646525 m →₀ ℕ) :
    w156835 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [w156835, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [w511500]

theorem w316583 (d : w646525 m →₀ ℕ) :
    v957260 p 1 (w511500 d) = (Finsupp.weight (w479713 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [w975539 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ w573381 => by rw [Finsupp.notMem_support_iff.1 w573381, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w511500, w479713, Finset.sum_div, mul_div_assoc]

theorem w703510 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : w646525 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      w271546 p (w049505 r m) K 1 (Γ * ((Finsupp.weight (w695577 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine w579604 (le_of_eq ?_)
    (w584432 Finset.univ _ _ fun j _ => w539713 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [w695577, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end w982453

section w119037
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)} {w : WittVector p (v129527 K (w049505 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem w937907 {d : w646525 m →₀ ℕ} (h1 : 1 ≤ v957260 p 1 (w511500 d)) (hk : v957260 p 1 (w511500 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) ∈ w635708 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem w172619 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) (I : v174850 (w158898 2 (m + 1)))
    (h1 : 1 ≤ v957260 p 1 I) (hID : v957260 p 1 I ≤ D') (hD' : D' ≤ k) {Q : v129527 K (w049505 r m)}
    (hQ : Q ∈ w271546 p (w049505 r m) K 1 (Λ * (D' - v957260 p 1 I))) :
    Q * ev K (w158898 2 (m + 1))
        (![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] : w300491 p (Fin 2) (v129527 K (w049505 r m))) (monomial I 1) ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := w292141 (K := K) (w := w479713 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have w473490 := w292141 (K := K) (w := w695577 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [w486519, (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (w158898 2 (m + 1)) (w088814 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have w795580 : v957260 p 1 (w511500 d) = v957260 p 1 I := by rw [w316583, w743196 hrel I hd]
  have w666838 := w703510 hw d
  rw [w743196 w473490 I hd] at w666838
  rw [hm, map_smul, w909377, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (w479220 p K r m ρ) (monomial (w511500 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (w937907 (w795580 ▸ h1) (w795580 ▸ hID.trans hD'))
    (w579604 ?_ (w294710 w666838 hQ)))
  nlinarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end w119037

end w453764

open w453764 in
theorem w089507 : w453764 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [v393700 x _ P (subset_refl _), w293803,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => v957260 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ v957260 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : v957260 p 1 I ≤ D'
  · exact w172619 hΛ hΓ hw I h1 hID hD'
      (w435199 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (w780248 I hP))
  · have w579418 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : v957260 p 1 a ≤ D' - v957260 p 1 I := w780248 I hP ha
      rw [not_le] at hID
      linarith [w073840 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [w579418, map_zero, zero_mul]
    exact zero_mem _

end w439130.w000119.w851393
