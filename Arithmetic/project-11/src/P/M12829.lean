import P.M93603
import P.M22150

noncomputable section

namespace w403962.w759676

open MvPolynomial w548559 w357961.w560388.w846893

section w789777

variable (p : ℕ) [Fact p.Prime]

private abbrev w299619 (s m : ℕ) := Option (Fin s) × Fin m

private def w022091 {s m : ℕ} (v : w299619 s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def w350465 {s m : ℕ} (v : w299619 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def w990238 {A : Type} [CommRing A] {s m : ℕ} (y : w299619 s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  w058437 p 1 (fun j => y (none, j)) ^ n * w058437 p 1 (fun j => y (some i, j))

private def w387622 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (w299619 s m) R :=
  (w990238 p (X : w299619 s m → MvPolynomial (w299619 s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def w952310 (R : Type) [CommRing R] {s m : ℕ} :
    w299619 s m → MvPolynomial (w979338 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def w729551 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : w299619 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def w721808 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : w049458 R s m) : MvPolynomial (w979338 s m) R :=
  ∑ b ∈ (aeval (w387622 p R e) q).support, C ((aeval (w387622 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (w350465 p) b) *
      ∏ v ∈ b.support, w952310 p R v ^ b v

omit [Fact p.Prime] in
private theorem w583058 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (w058437 p x₀ y).coeff 0 = x₀ := by
  simp [w058437]

omit [Fact p.Prime] in
private theorem w076143 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (w058437 p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [w058437, h]

private theorem w332148 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem w407347 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : w299619 s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (w990238 p y n i) = w990238 p (fun v => g (y v)) n i := by
  simp [w990238, w506519.w345637]

omit [Fact p.Prime] in
private theorem w799625 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    w790130 (w075054 (R := R) (w022091 p (s := s) (m := m))) 0 m
      (w058437 p (A := MvPolynomial (w299619 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [w058437] using (w075054 (R := R) (w022091 p (s := s) (m := m))).one
  · simp only [w058437, WittVector.coeff_mk]
    split_ifs with h
    · refine w577907 _ (le_of_eq ?_) (w035019 (R := R) (w022091 p) (c, ⟨j,
        h⟩))
      simp only [w022091]
      push_cast
      ring
    · exact zero_mem _

private theorem w606049 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (w299619 s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    w387622 p R e v ∈ w603586 (w022091 p) (w087422 p v : ℤ) := by
  have hm := w577907 (R := R) (w022091 p (s := s) (m := m))
  have h : w790130 (w075054 (R := R) (w022091 p (s := s) (m := m))) 0 m
      (w990238 p (X : w299619 s m → MvPolynomial (w299619 s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [w990238, add_zero] using
      w790130.mul hm (w790130.pow hm (w799625 p none) _) (w799625 p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w087422]
  push_cast
  ring

private theorem w781415 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : w049458 R s m)
    (hq : w821299 (w087422 p) W q) : w821299 (w022091 p) W (aeval (w387622 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (w299619 s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (w299619 s m) R)).injective p
    rw [← w200735] at hq ⊢
    exact w338339 _ _ _ (fun v => w606049 p e v) hq

omit [Fact p.Prime] in
private theorem w722887 {s m : ℕ} (b : w299619 s m →₀ ℕ) :
    Finsupp.weight (w350465 p) b ≤ Finsupp.weight (w022091 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, w350465, w022091]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem w958029 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem w349360 {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : w049458 R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : w299619 s m →₀ ℕ) :
    (aeval (w387622 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      w387622 p R e v ∈ (MvPolynomial.map (σ := w299619 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨w387622 p K e v, by
      rw [w387622, w387622, ← WittVector.map_coeff, w407347]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact w958029 V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem w573306 {R : Type} [CommRing R] {s m : ℕ} (v : w299619 s m) :
    w952310 p R v ∈ w603586 (w112940 p) ((2 * w350465 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine w577907 _ (Nat.cast_le.2 ?_)
      (w035019 (R := R) (w112940 p) (Sum.inl (none, j.succ)))
    simp only [w112940, w350465, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (w075054 (R := R) (w112940 p (s := s) (m := m))).mul
      (w403962.w797579 (w075054 (R := R) (w112940 p (s := s) (m := m)))
        (w035019 (R := R) (w112940 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (w035019 (R := R) (w112940 p) (Sum.inl (some i, j.succ)))
    refine w577907 _ (le_of_eq ?_) h
    simp only [w112940, w350465, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem w441841 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : w049458 R s m)
    (hq : w821299 (w087422 p) W q) : w821299 (w112940 p) (2 * W) (w721808 p R W e q) := by
  classical
  rw [← w200735]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (w350465 p) b ≤ W :=
    (w722887 p b).trans (w781415 p K e q hq b hb)
  have hG := w410214 (fun v => 2 * w350465 p v) (w112940 p) (w952310 p R)
    (w573306 p) b
  rw [Finsupp.prod] at hG
  have h := (w075054 (w112940 p)).mul ((w075054 (w112940 p)).mul
    (w582920 (w112940 p) ((aeval (w387622 p R e) q).coeff b))
    (w403962.w797579 (w075054 (w112940 p))
      (w035019 (R := R) (w112940 p) (Sum.inl (none, 0) : w979338 s m))
      (W - Finsupp.weight (w350465 p) b))) hG
  refine w577907 (w112940 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * w350465 p v) b =
      2 * Finsupp.weight (w350465 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : w112940 p (Sum.inl (none, 0) : w979338 s m) = 1 := by simp [w112940]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have w159720 : (Finsupp.weight (w350465 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem w687819 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : w049458 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : w979338 s m →₀ ℕ) : (w721808 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : w979338 s m, (X v : MvPolynomial (w979338 s m) R) ∈
      (MvPolynomial.map (σ := w979338 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : w299619 s m,
      w952310 p R v ∈ (MvPolynomial.map (σ := w979338 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [w721808, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact w958029 V (w349360 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem w069534 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : w049458 R s m) (f : R →+* A) (y : w299619 s m → A) :
    eval₂ f y (aeval (w387622 p R e) q) = eval₂ f (fun v =>
      (w990238 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (w299619 s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (w387622 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, w387622]
  rw [← WittVector.map_coeff, w407347]
  simp

private theorem w994490 {A : Type} [CommRing A] {x₀ x' u₀ w060660 a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * w060660 = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * w060660) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem w241307 {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (w058437 p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [w548559.w763967]
  intro j hj
  rw [w548559.w704070]
  rcases j with _ | j
  · rw [w583058, pow_zero, pow_one, hc]
  · rw [w076143 p _ _ (by omega : j < m), hy]

private theorem w276263 {A : Type} [CommRing A] [CharP A p]
    (w003307 : w561688 p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (w990238 p (w729551 p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have w592256 : WittVector.truncate (m + 1)
      (w990238 p (w729551 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [w990238, map_mul, map_pow,
      w241307 p u a (fun j => w729551 p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      w241307 p (u' i) (t i * a)
        (fun j => w729551 p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, w332148, w332148] at h
  rw [w548559.w763967.1 w592256 n hn, ← w994490 (hx i) ha (ht i) h0,
    ← w003307 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, w548559.w704070]

omit [Fact p.Prime] in
private theorem w099305 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : w299619 s m) :
    w398704 p (m := m) u u' t (Sum.inl (none, 0)) ^ w350465 p v *
        w729551 p u u' a (fun i => t i * a) v =
      eval₂ f (w398704 p u u' t) (w952310 p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [w952310, w729551, w350465, eval₂_X, w398704, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [w952310, w729551, w350465, eval₂_mul, eval₂_pow, eval₂_X, w398704,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end w789777

theorem w338110 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w016976 p K := by
  intro p _ K _ _ w003307 w815617 R _ _ s m W V q hV hW e
  refine ⟨w721808 p R W e q, w687819 p e q V hV, w441841 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := w815617 R A (w299619 s m) (w979338 s m) f.toRingHom (w350465 p) W
    (aeval (w387622 p R e) q) (w729551 p u u' a fun i => t i * a) (w952310 p R)
    (w398704 p u u' t) (Sum.inl (none, 0))
    (fun b hb => (w722887 p b).trans (w781415 p K e q hW b hb))
    (w099305 p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [w069534]
  congr 2
  funext v
  rw [w276263 p w003307 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end w403962.w759676
