module
public import P.M28601
public import P.M40799
public import P.M58809
public import P.M97410
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
namespace w349723
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w764083 w439130.v262029.w988133.v645707.w735106
open Fintype (card)

section w991617
variable {τ : Type} {w : ℕ}

def w357796 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := v686540 (w ^ e) (w ^ e) F

private theorem w980114 (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem w438408 (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem w228214 (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : w357796 w e F) : w357796 w e' F :=
  w587752 hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem w456182 {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : v686540 d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : w357796 w e F :=
  w587752 hF hd hb

theorem w497452 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : w357796 w e F)
    (hG : w357796 w e G) : w357796 w (e + 1) (F + G) := by
  have h4 := w980114 hw e
  have h1 := w438408 hw e
  exact w587752 (w492586 hF hG) (by omega) (by omega)

theorem w230328 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : w357796 w e F)
    (hG : w357796 w e G) : w357796 w (e + 1) (F * G) := by
  have h4 := w980114 hw e
  have h1 := w438408 hw e
  exact w587752 (w779533 hF hG) (by omega) (by omega)

theorem w587152 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : w329431 (w ^ e) (w ^ e) k F) (hk : k ≤ w) : w357796 w (e + 3) F := by
  have h1 := w438408 hw e
  have w694113 : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have w976842 := Nat.mul_le_mul_right (w ^ e) hk
  have w056385 := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine w587752 hF ?_ ?_
  · rw [w694113]
    exact w976842.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [w694113]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem w129842 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : w357796 w e F)
    (hk : k ≤ w) : w357796 w (e + 3) (F ^ k) := by
  have h := w745124 (w617789 (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact w587152 hw h hk

theorem w277185 {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, w357796 w e (f i)) :
    w357796 w (e + 1) (∑ i ∈ u, f i) := by
  have h := w443692 u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := w980114 hw e
  exact w587752 h (by omega) (by omega)

private theorem w611016 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem w869841 {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, w357796 w e (M i j)) :
    w357796 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have w220495 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), v686540 (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := w696734 (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact w587152 hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact w611016 hw hκ
  have h := w443692 Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ w220495
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := w980114 hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact w587752 h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end w991617

section w110496
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

def w810337 (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, w534390.lift Sum.inl (𝒮.A l')

def v198511 : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  w534390.lift Sum.inl (Polynomial.derivative 𝒮.W) * w534390.lift Sum.inl 𝒮.B * ∏ l, w534390.lift Sum.inl (𝒮.A l)

def w319351 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  w534390.w055177 𝒮 Sum.inl Z l * w810337 𝒮 l

def w848004 (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def w599442 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => w319351 𝒮 (w848004 j) (I i)

def w430281 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (w395530.w827702 (w599442 𝒮 I) (fun i => w319351 𝒮 Z (I i)) (fun j => w319351 𝒮 (w848004 j) l)
    (w319351 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem w828155 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    w930919 p t θ F = Polynomial.eval₂RingHom (w021680 p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem w424198 : w930919 p t θ (v198511 (ι := ι) 𝒮) = w930919 (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    w930919 (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, w930919 (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [v198511, w828155, map_mul, map_prod]
  simp only [← w828155, w534390.w812813]

theorem w022193 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : w930919 p t θ (v198511 (ι := ι) 𝒮) ≠ 0) :
    w930919 p t θ (w319351 𝒮 Z l) =
      𝒮.w481404 (p ∘ Sum.inl) t θ (fun k => w021680 p t (Z k)) l * w930919 p t θ (v198511 (ι := ι) 𝒮) := by
  rw [w424198] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, w930919 (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : w930919 p t θ (w810337 (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, w930919 (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [w810337, w828155, map_prod]
    simp only [← w828155, w534390.w812813]
  rw [w319351, w828155, map_mul, ← w828155, ← w828155, hc,
    w534390.w972586 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => w930919 (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem w263847 (j : Fin s) : (fun k => w021680 p t (w848004 (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [w848004]
  · by_cases h : k = j
    · subst h; simp [w848004]
    · simp [w848004, h]

theorem w621782 {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    w395530.w827702 (x • M) (x • a) (x • c) (x * α) = x • w395530.w827702 M a c α := by
  ext (i | i) (j | j) <;> simp [w395530.w827702]

theorem w673164 (I : Fin s → σ ⊕ Fin r) (h : w930919 p t θ (v198511 (ι := ι) 𝒮) ≠ 0) :
    w930919 p t θ (w599442 (ι := ι) 𝒮 I).det = w930919 p t θ (v198511 (ι := ι) 𝒮) ^ s * 𝒮.v015178 (p ∘ Sum.inl) t θ I := by
  rw [w828155, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (w021680 p t) θ).mapMatrix (w599442 (ι := ι) 𝒮 I) =
      w930919 p t θ (v198511 (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.w481404 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w599442, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← w828155, w022193 𝒮 p t θ _ _ h, w263847]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem w708305 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : w930919 p t θ (v198511 (ι := ι) 𝒮) ≠ 0) :
    w930919 p t θ (w430281 𝒮 Z I l) = w930919 p t θ (v198511 (ι := ι) 𝒮) ^ (s + 1) *
      (w395530.w827702 (Matrix.of fun j i => 𝒮.w481404 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.w481404 (p ∘ Sum.inl) t θ (fun k => w021680 p t (Z k)) (I i))
        (fun j => 𝒮.w481404 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.w481404 (p ∘ Sum.inl) t θ (fun k => w021680 p t (Z k)) l)).det := by
  rw [w430281, w828155, w395530.w180984]
  set x := w930919 p t θ (v198511 (ι := ι) 𝒮)
  have e : w395530.w827702 ((w599442 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (w021680 p t) θ))
      ((Polynomial.eval₂RingHom (w021680 p t) θ) ∘ fun i => w319351 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (w021680 p t) θ) ∘ fun j => w319351 𝒮 (w848004 j) l)
      ((Polynomial.eval₂RingHom (w021680 p t) θ) (w319351 𝒮 Z l)) =
      w395530.w827702 (x • Matrix.of fun j i => 𝒮.w481404 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.w481404 (p ∘ Sum.inl) t θ (fun k => w021680 p t (Z k)) (I i))
        (x • fun j => 𝒮.w481404 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.w481404 (p ∘ Sum.inl) t θ (fun k => w021680 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, w599442, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← w828155,
        w022193 𝒮 p t θ _ _ h, w263847, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← w828155,
        w022193 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← w828155,
        w022193 𝒮 p t θ _ _ h, w263847, x]
      ring
    · rw [← w828155, w022193 𝒮 p t θ _ _ h]
      ring
  rw [e, w621782, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem w376664 (c : γ → K) (l : σ ⊕ Fin r) (hW : w930919 c t θ 𝒮.W = 0) :
    𝒮.v703907 c t θ ↔ w930919 c t θ (Polynomial.derivative 𝒮.W) * w930919 c t θ 𝒮.B *
      ∏ l, w930919 c t θ (𝒮.A l) ≠ 0 := by
  simp only [w156643.v703907, w156643.v724479, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end w110496

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem w241848 {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem w531224 {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

def w335758 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def w449477 {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (w599442 𝒮 I').det ^ (m I' : ℕ)) * (w599442 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def w268090 (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ) :=
  v198511 𝒮 * (w599442 𝒮 I).det

def w136357 (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ) :=
  w430281 𝒮 (w335758 n b) I l ^ n * (w599442 𝒮 I).det ^ n +
    ∑ k : Fin n, w449477 𝒮 b I l k * w430281 𝒮 (w335758 n b) I l ^ (k : ℕ) * w268090 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : w620880 γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem w407617 (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (v198511 (ι := w620880 γ σ s r n) 𝒮) ≠ 0)
    (w159613 : 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y) (I j) = 0) :
    w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w136357 𝒮 n b I l) =
      w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w268090 𝒮 n I) ^ n *
        w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I)
          (w326534 u b I l k) * 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := w930919 p t ϑ (v198511 (ι := w620880 γ σ s r n) 𝒮) with w963605
  have hmm : ∀ I', w930919 p t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I' := fun I' => w673164 𝒮 p t ϑ I' hΔ
  set w552650 := w930919 p t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I).det with w974179
  have w438260 : w552650 ≠ 0 := by rw [w974179, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) w159613
  have hdir : (fun k => w021680 p t (w335758 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ w377315 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [w335758, w021680, p, w377315]
  have hN := w708305 𝒮 p t ϑ (w335758 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) (I j) +
      ∑ j', y j' * 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← w534390.w875236]
    exact hy j
  have w700477 := w395530.w343526 (Matrix.of fun j i =>
    𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) w159613
    (fun i => 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) (I i))
    (fun j => 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) l) y hy'
  have hx : w930919 p t ϑ (w430281 𝒮 (w335758 n b) I l) / (Δ * w552650) =
      𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y) l := by
    rw [hN, ← w700477, w974179, hmm, w534390.w875236 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ w377315 u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := w159613
    field_simp
    simp only [w156643.v015178, ← w963605]
    ring
  have hD : w930919 p t ϑ (w268090 𝒮 n I) = Δ * w552650 := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, w930919 p t ϑ (w449477 𝒮 b I l k) =
      w552650 ^ n * aeval (fun I' => 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I)
        (w326534 u b I l k) := by
    intro k
    have w502249 : (fun I' => 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => w930919 p t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det / w552650 := by
      funext I'
      rw [w974179, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [w502249, show w326534 u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      w241848 (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => w930919 p t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det) w552650 w438260]
    simp only [w449477, w828155, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [w021680, p]
  rw [w828155, w136357]
  simp only [map_add, map_mul, map_pow, map_sum, ← w828155, hH, hD]
  rw [w531224 _ _ _ (mul_ne_zero hΔ w438260), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w410383 {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : v686540 g (g + g) h)
    (hg : g + g ≤ w ^ 2) : w357796 w 2 (w534390.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  w456182 (w534390.w779593 Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem w891801 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, v686540 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : w357796 w 5 (w810337 (ι := ι) 𝒮 l) := by
  have h := w696734 (fun l' => w534390.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => w410383 (w587752 (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact w587152 hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem w871989 {ι : Type} (hw : 4 ≤ w) (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B)
    (hA : ∀ l, v686540 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    w357796 w 6 (v198511 (ι := ι) 𝒮) := by
  have hW' := w410383 (ι := ι) (w587112 hW) hg
  have hB' := w410383 (ι := ι) (w587752 hB le_rfl (by omega)) hg
  have h := w696734 (fun l => w534390.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => w410383 (w587752 (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact w230328 hw (w228214 hw (by norm_num) (w230328 hw hW' hB')) (w587152 hw h hι)

theorem w641487 {ι : Type} (hw : 4 ≤ w) (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B)
    (hA : ∀ l, v686540 g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (w512847 : ∀ k, v992012 (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    w357796 w 6 (w319351 𝒮 Z l) := by
  have h := w534390.w205133 𝒮 Sum.inl_injective w512847 (w587752 hW (by omega) (by omega))
    (w587752 hB (by omega) (by omega)) l (w587752 (hA l) (by omega) (by omega))
  have h2 : w357796 w 2 (w534390.w055177 𝒮 Sum.inl Z l) := w456182 h (by omega) hg
  exact w230328 hw (w228214 hw (by norm_num) h2) (w891801 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w209491 {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, w357796 w e (M i j)) (ha : ∀ i, w357796 w e (a i)) (hc : ∀ j, w357796 w e (c j))
    (hα : w357796 w e α) : ∀ i j, w357796 w e (w395530.w827702 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem w427618 {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    v992012 (g + 1) (w848004 (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact w175792 (w450958.w231464 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [w848004] using w175792 (w439130.w290523.w451509.v686540.w712283.w002415) (Nat.zero_le (g + 1))
    · simpa [w848004, h] using w450958.w231464 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem w941756 {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    v992012 (g + 1) (w335758 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact w175792 (w450958.w721313 _) (by omega)
  · exact w450958.w231464 _

theorem w223732 {n : ℕ} (hw : 4 ≤ w)
    (w557112 : ∀ I', w357796 w 10 (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : w357796 w 15 (w449477 𝒮 b I l k) := by
  refine w277185 hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := w745124 (w696734 (fun I' => (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det) w557112
    (fun I' => (m I' : ℕ)) Finset.univ) (w557112 I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : w357796 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ w620880 γ σ s r n) ⊕ Fin s) ℤ)) :=
    w456182 (w467643 (w450958.w721313 _)) (Nat.zero_le _) (w438408 hw 13)
  exact w230328 hw hC (w587152 hw h hn)

theorem w099515 {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : w357796 w 10 (w430281 𝒮 (w335758 (s := s) (r := r) n b) I l))
    (hm : w357796 w 10 (w599442 (ι := w620880 γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, w357796 w 15 (w449477 𝒮 b I l k)) (hD : w357796 w 11 (w268090 𝒮 n I)) (hn : n ≤ w) :
    w357796 w 19 (w136357 𝒮 n b I l) := by
  unfold w136357
  have h1 := w230328 hw (w129842 hw hN hn) (w129842 hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      w357796 w 17 (w449477 𝒮 b I l k * w430281 𝒮 (w335758 n b) I l ^ (k : ℕ) * w268090 𝒮 n I ^ (n - k)) := by
    intro k _
    exact w230328 hw (w230328 hw (hH k)
      (w228214 hw (by norm_num) (w129842 hw hN (k.2.le.trans hn))))
      (w228214 hw (by norm_num) (w129842 hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact w497452 hw (w228214 hw (by norm_num) h1) (w277185 hw (by norm_num) _ _ hcard h2)

end Bounds

end w349723

open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w764083 w349723
open Fintype (card)

theorem w059677 : w006556 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with w381514
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have w221939 : s ≤ w := by omega
  have w653346 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold w522146 at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : v686540 g g 𝒮.W := hS.2.1
  have hB : v686540 g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, v686540 g g (𝒮.A l) := hS.2.2.2.1
  have w777573 := w871989 (ι := w620880 γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', w357796 w 6 (w319351 𝒮 (w848004 (ι := w620880 γ σ s r n) j) l') := fun j l' =>
    w641487 𝒮 hw hW hB hA hg2 hι _ (fun k => w427618 j k) l'
  have hL : ∀ l', w357796 w 6 (w319351 𝒮 (w335758 (s := s) (r := r) n b) l') := fun l' =>
    w641487 𝒮 hw hW hB hA hg2 hι _ (fun k => w941756 (r := r) b k) l'
  have w557112 : ∀ I', w357796 w 10 (w599442 (ι := w620880 γ σ s r n) 𝒮 I').det := fun I' =>
    w869841 hw (by norm_num) (by rw [Fintype.card_fin]; exact w221939) _ fun j i => hT j (I' i)
  have w285842 : w357796 w 10 (w430281 𝒮 (w335758 (s := s) (r := r) n b) I l) :=
    w869841 hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (w209491 _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : w357796 w 11 (w268090 𝒮 n I) :=
    w230328 hw (w228214 hw (by norm_num) w777573) (w557112 I)
  have hPs := w099515 𝒮 hw b I l w285842 (w557112 I) (w223732 𝒮 hw w557112 w653346 hcard b I l) hDs w653346
  refine ⟨w268090 𝒮 n I, w136357 𝒮 n b I l, ?_, ?_, ?_⟩
  · have w206190 : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact w587752 hDs (w206190.trans hfin) (w206190.trans hfin)
  · exact w587752 hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have w172797 : w930919 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.v703907 (algebraMap S S' ∘ c) t ϑ ↔
      w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (v198511 (ι := w620880 γ σ s r n) 𝒮) ≠ 0) := fun w547309 => by
    rw [w424198, hpc]
    exact w376664 𝒮 t ϑ _ l w547309
  have w675665 : w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w268090 𝒮 n I) =
      w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (v198511 (ι := w620880 γ σ s r n) 𝒮) *
        w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro w845915 w547309 hD
    rw [w675665] at hD
    have hΔ := left_ne_zero_of_mul hD
    have w438260 := right_ne_zero_of_mul hD
    rw [w673164 𝒮 _ t ϑ I hΔ] at w438260
    have w159613 : 𝒮.v015178 (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul w438260
    have hreg := (w172797 w547309).mpr hΔ
    obtain ⟨y, hy⟩ := w395530.w079990 (Matrix.of fun j i =>
      𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) w159613
      (fun i => 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) 0) (I i))
    have w573381 : ∀ j, 𝒮.w481404 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ w377315 u b) y) (I j) = 0 :=
      fun j => by rw [w534390.w875236]; exact hy j
    rw [w407617 𝒮 c u t ϑ b I l hΔ w159613 y w573381, w845915 hreg y w159613 w573381, mul_zero]
  · intro w524185 hreg y w159613 w573381
    have hΔ := (w172797 hreg.1).mp hreg
    have hm0 : w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (w599442 (ι := w620880 γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [w673164 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) w159613
    have hP := w524185 hreg.1 (by rw [w675665]; exact mul_ne_zero hΔ hm0)
    rw [w407617 𝒮 c u t ϑ b I l hΔ w159613 y w573381] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [w675665]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end w439130.v262029.w988133.v645707.w049159
