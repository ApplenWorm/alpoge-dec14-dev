import P.M55994
import P.M55419
import P.M58526
import P.M00631

noncomputable section
namespace w439130.w078010
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)

def w000635 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma w716140 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (w000635 (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (w000635 (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, w000635, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem w892022 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    w367982 (p := p) (w000635 (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold w367982
  rw [w716140, map_pow, map_C]
  simp


section w270899
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def w552270 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def w574276 : w560912 (MvPolynomial σ R) where
  F := w552270 w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma w991514 : Monotone (w574276 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma w254217 {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ w008858.w384247 w N)
    (h2 : P ∈ w552270 w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end w270899

private lemma w579283 {A α : Type} [CommRing A] (Ψ : w560912 A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (w008858.w797579 Ψ (hf i) (c i)) ih

private lemma w174606 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : w560912 A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (w579283 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (w579283 Ψ u (fun _ => s) hu c)

private def w738039 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : w632181 (MvPolynomial (Fin n) K) n m) : w632181 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma w235076 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : w632181 (MvPolynomial (Fin n) K) n m) :
    R = w738039 keep R + w738039 (fun b c => ¬ keep b c) R := by
  unfold w738039
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma w293795 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : w560912 A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : w632181 (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (w738039 keep R) ∈ Ψ.F X := by
  unfold w738039
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (w174606 Ψ hK u g s ω hu hg b c _)

private lemma w133707 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : w560912 A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : w403795 p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (w403795.v665726 : w403795 p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma w444346 {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : w560912 A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, w403795 p Ψ 0 γ m (y i))
    (i : Fin n) : w403795 p Ψ 0 γ m (w092630 p K y (w000635 hn a i)) := by
  unfold w000635
  split_ifs
  · simpa [w092630] using hy i
  · have h1 := (w133707 Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (w133707 Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [w092630, sub_eq_add_neg] using h1.add hΨ (h2.v480196 hΨ)

private lemma w835328 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : ι => m + 1) := by
  simp only [w357961.w560388.w846893.w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma w323136 {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : w007973 K (m + 1) ι) :
    w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1)
      (w317477 p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : v973332 (fun _ : ι => m + 1) => (w317477 p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => w835328 m v.1.1 v.2
  simp only [w357961.w560388.w846893.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma w765961 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (w092630 p K y P) =
      w092630 p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma w348134 {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (w092630 p K y P).coeff j = (w092630 p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (w092630 p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have w315725 : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (w315725 ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma w350268 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (w092630 p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w092630, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, w092630, coe_eval₂Hom, eval₂_X]

private lemma w059476 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → w632181 (MvPolynomial (Fin n) K) n M) (q : w632181 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * w944057 p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : w548559.w821299 (w944057 p) w q) :
    eval₂ (aeval x₀).toRingHom g (w415517 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (w125640 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold w415517
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have w018422 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * w944057 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, w018422]
  have w728137 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * w944057 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (w944057 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have w462571 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (w944057 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (w944057 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [w728137, ← w462571]
  ring

private lemma w186963 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : v174850 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, w731930 p a l := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma w653699 {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ w552270 w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma w689196 {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ w552270 w 0 := by
  intro b hb
  simp

private lemma w469480 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (w125640 p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [w125640]

private lemma w286275 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (w125640 p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w125640]
  split_ifs <;> simp

theorem w040974 (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → w632181 (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : w300491 p (Fin n) A) (v : Fin n × Fin m),
      (w092630 p K x (Matrix.of fun i j =>
          pderiv j (w000635 hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * w944057 p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (w092630 p K x (w000635 hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : w632181 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ w438135 p K n m)
    (w895881 : ∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ m) (hw : w821299 (w944057 p) w q)
    (w307406 : ∀ b, (∃ i, Finsupp.weight (w125640 p i) b < L * p ^ m) →
      (w415517 p K D w (w367982 (p := p) (w000635 hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (w578634 p m (w317477 p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (w124366 p K e m D q)).support,
      w731930 p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := w000635 (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := w415517 p K D w (w367982 (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := w124366 p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : w300491 p ι A),
      algebraMap K A c ^ (2 * w) * w357961.w560388.w846893.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (w092630 p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (w367982 (p := p) f) =
        algebraMap K A c := by
      rw [hf, w892022, aeval_C]
      rfl
    have w557112 : (w092630 p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← w350268]
      exact hΔ
    rw [hR, w059476 D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← w557112]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold w124366
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have w994600 : ∀ P : MvPolynomial (Fin n) K,
        w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => w614688 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [w357961.w560388.w846893.ev, aeval_rename]
      rfl
    have h0 : ∀ i, w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) y
        (X (w614688 m i)) = (y i).coeff 0 := fun i => by
      rw [w357961.w560388.w846893.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) y
        (X (w203001 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [w357961.w560388.w846893.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, w994600]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set w736143 := w738039 (fun b c' => μ b c' ≤ N) R with w551013
  set w725071 := w738039 (fun b c' => ¬ μ b c' ≤ N) R with w360641
  have hsplit : R = w736143 + w725071 := w235076 _ R
  set U := w317477 p (fun _ : ι => m + 1) K with hU
  set ω : v973332 (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → w007973 K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → w007973 K (m + 1) ι :=
    fun v => (w092630 p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have w623420 : ∀ i, w403795 p (w008858.w883223 ω) 0 1 m (U (e.symm i)) ∧
      w403795 p (w574276 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, w835328 m _ (by omega)]
    · exact w008858.w767254 ω (le_of_eq (by simp [hω]))
        (w008858.w816979 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact w991514 ω (le_of_eq (by simp [hω]))
        (w653699 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have w902986 : ∀ i, w403795 p (w008858.w883223 ω) 0 1 m
      (w092630 p K (fun i => U (e.symm i)) (f i)) := fun i =>
    w444346 _ (w008858.w767254 ω) hn _ 1 _ (fun i => (w623420 i).1) i
  have w951366 : ∀ i, w403795 p (w574276 ω) 0 (-1) m
      (w092630 p K (fun i => U (e.symm i)) (f i)) := fun i =>
    w444346 _ (w991514 ω) hn _ (-1) _ (fun i => (w623420 i).2) i
  have hg1 : ∀ v, g v ∈ (w008858.w883223 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using w902986 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (w574276 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using w951366 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (w008858.w883223 (R := K) ω).F 1 := fun i => by
    simpa using (w623420 i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (w574276 (R := K) ω).F (-1) := fun i => by
    simpa using (w623420 i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (w007973 K (m + 1) ι) k ∈ (w008858.w883223 (R := K) ω).F 0 :=
    fun k => w008858.w734590 ω k
  have hK2 : ∀ k : K, algebraMap K (w007973 K (m + 1) ι) k ∈ (w574276 (R := K) ω).F 0 :=
    fun k => w689196 ω k
  have w314142 : Q ∈ w008858.w384247 (R := K) ω N := by
    intro b hb
    have h1 := w569758 p K ι n e m D q hq w895881 b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, w186963]
      calc ∑ l, w731930 p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have w221876 : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, w323136]
  have hle : eval₂ (aeval u).toRingHom g w736143 ∈ (w008858.w883223 (R := K) ω).F N :=
    w293795 _ (w008858.w767254 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have w560948 : eval₂ (aeval u).toRingHom g w725071 ∈ (w008858.w883223 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g w725071 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g w736143 := by
      rw [← w221876, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (w008858.w883223 (R := K) ω).mul (hK1 (c ^ (2 * w))) w314142
    rw [zero_add, map_pow] at this
    exact this
  have w804185 : eval₂ (aeval u).toRingHom g w725071 ∈ (w574276 (R := K) ω).F (-(N + 1)) := by
    refine w293795 _ (w991514 ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have w335774 : eval₂ (aeval u).toRingHom g w725071 = 0 := w254217 ω w560948 w804185
  set P : w300491 p ι (v129527 (w007973 K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (w007973 K (m + 1) ι))) l k) *
        w317477 p (fun _ : Unit => m + 1) (w007973 K (m + 1) ι) k with hP
  set τ := w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have w250770 : w578634 p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set w036358 : Fin n → v129527 (w007973 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with w277644
  set w415404 : Fin n × Fin m → v129527 (w007973 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (w092630 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with w475632
  have w886642 : ∀ v : v973332 (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, w357961.w560388.w846893.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) w036358).toRingHom w415404 X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval w036358 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((w317477 p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [w835328 m _ (Nat.succ_pos m)]
      exact w886642 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((w092630 p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, w765961 τ]
      refine w348134 m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, w835328 m _ (by omega)]
      exact w886642 _
  have w825680 : eval₂ (aeval (R := K) w036358).toRingHom w415404 w725071 = 0 := by rw [← hcomp, w335774, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) w036358).toRingHom w415404 w736143 := by
    rw [key _ P, hsplit, eval₂_add, w825680, add_zero]
  set w304191 : v973332 (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with w704001
  set Ψ := w008858.w883223 (R := w007973 K (m + 1) ι) w304191 with hΨ
  have w434792 : Monotone Ψ.F := w008858.w767254 w304191
  have hPb : ∀ l, w403795 p Ψ 0 1 m (P l) := by
    intro l
    refine w403795.add w434792 (fun j _ => ?_) (w403795.v078602 w434792 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact w434792 (by positivity) (w008858.w734590 w304191 _)
    · have h1 : w403795 p Ψ 0 1 m (w317477 p (fun _ : Unit => m + 1) (w007973 K (m + 1) ι) k) := by
        intro j hj
        rw [w835328 m _ (show j < m + 1 by omega)]
        exact w434792 (le_of_eq (by simp [w704001]))
          (w008858.w816979 w304191 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (w133707 Ψ w434792 m (a l)).mul w434792 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have w722229 : ∀ i, w036358 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have w763817 : ∀ k : K, algebraMap K (v129527 (w007973 K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact w008858.w734590 w304191 _
  have w308529 : ∀ v, w415404 v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with w573381
    · have h : w092630 p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [w573381, hf]
        simp [w000635, w092630, hz]
      change (w092630 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : w092630 p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (w007973 K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (w007973 K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [w000635, ← hz, w573381, ite_false, w092630, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (w092630 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact w008858.w734590 w304191 _
  have hbound : eval₂ (aeval (R := K) w036358).toRingHom w415404 w736143 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine w293795 Ψ w434792 w763817 w036358 w415404 1 _ w722229 w308529 _ R _ fun b hb c' _ hk => ?_
    have w264725 : ∀ i, L * p ^ m ≤ Finsupp.weight (w125640 p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (w307406 b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (w125640 p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (w125640 p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => w264725 i
    have hsum' : (Finsupp.weight (w125640 p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (w125640 p i) b : ℤ) := by exact_mod_cast hsum
    rw [← w286275]
    rw [hμ] at hk
    simp only at hk
    rw [← w469480] at hk
    linarith
  intro I hI
  rw [w250770] at hI
  have w713276 : (eval₂ (aeval (R := K) w036358).toRingHom w415404 w736143).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (w007973 K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 w713276)
  have w943772 : Finsupp.weight w304191 I = w731930 p I () := by
    rw [w704001, w186963]
    simp
  rw [w943772, hN] at hmem
  push_cast at hmem ⊢
  linarith

end w439130.w078010
