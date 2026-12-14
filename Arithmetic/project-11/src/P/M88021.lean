import P.M58935
import P.M81211

noncomputable section
namespace w403962.w897473
open w357961.w560388.w846893 MvPolynomial
open w357961.w560388.w846893.w270500 (w405203 w023259 w682818 w772912)
open w357961.w080701 (w702044)

private abbrev w318461 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def w584160 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    v129527 K w501759 →ₐ[K] v129527 K (w318461 d) :=
  rename (w405203 (fun l : Fin 5 => (l, i)) (w103486 := w501759) (dep := w318461 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

private theorem w626846 (x y : ℝ) :
    w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

private theorem w619949 (A B : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ A * w271546 p dep K ω x) (hQ : Q ∈ B * w271546 p dep K ω y) :
    P * Q ∈ (A * B) * w271546 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (w626846 x y) h

private theorem w413573 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (hQ : Q ∈ w271546 p dep K ω y) :
    P * Q ∈ M * w271546 p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (w626846 x y) h

private theorem w500730 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (h : x ≤ y) : P ∈ M * w271546 p dep K ω y :=
  mul_le_mul' le_rfl (w579604 h) hP

private theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w988161 {c γ : ℝ} (hc : 0 ≤ c) {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K (fun l => c * ω l) (c * γ) := by
  refine w606670.2 fun a ha => ?_
  have e : v957260 p (fun l => c * ω l) a = c * v957260 p ω a := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (w606670.1 hQ a ha) hc

private theorem w627239 {α : Type} (M : Submodule K (v129527 K dep))
    (A : α → Submodule K (v129527 K dep)) (y : α → v129527 K dep) {a b c e β : ℝ} (w195375 : e + a ≤ β)
    (w117257 : b ≤ β) (w877520 : c ≤ β) (hA : ∀ i, A i ≤ w271546 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * w271546 p dep K ω a ⊔ M * w271546 p dep K ω b)
    (hc : ∀ i, y i ∈ w271546 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ w271546 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * w271546 p dep K ω (S.card * a) ⊔
      M * w271546 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact w860551
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (w860551 (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨w615803, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      w579604 (by push_cast; linarith) (w294710 (hA j hx) (w615803 hz)), ?_⟩
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v w573381 => w294710 (w615803 hu) w573381) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + w838305 * y j := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact w500730 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w500730 _ (w413573 M hy2 w442253)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
    · exact w500730 _ (w413573 M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem w652207 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (z : w300491 p ι S) :
    ev K w103486 (fun k => z (φ k)) = (ev K dep z).comp (rename (w405203 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, w695311, w695311]
  rfl

private theorem w550806 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : v129527 K w103486} (hQ : Q ∈ w360719 p w103486 K (fun k => ω (φ k)) γ) :
    rename (w405203 φ h) Q ∈ w360719 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ v957260 p ω _
  rw [w772912]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem w667164 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    w611698 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (w611698 G m0 q) := by
  fin_cases q
  · simp only [w611698, w263850, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [w611698]

private theorem w262202 (i : Fin d) :
    (WittVector.map (p := p) (w584160 K i : v129527 K w501759 →+* v129527 K (w318461 d))).comp
      (WittVector.map (p := p) (C : K →+* v129527 K w501759)) =
      WittVector.map (p := p) (C : K →+* v129527 K (w318461 d)) := by
  ext x j
  simp [WittVector.map_coeff, w584160]

variable {R : Type} [CommRing R]

private def w913391 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    w300491 p (Fin 2) (v129527 K w501759) :=
  fun q => eval₂ (WittVector.map C) (w317477 p w501759 K)
    (w611698 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def w953812 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    w300491 p (Fin 2 × Fin d) (v129527 K (w318461 d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => w317477 p (w318461 d) K (l, q.2))
    (w611698 G m0 q.1)

private theorem w983618 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    w300491.map (w584160 K i : v129527 K w501759 →+* v129527 K (w318461 d))
      (w913391 σ G m0 i) = fun j => w953812 σ G m0 (j, i) := by
  funext j
  simp only [w300491.map, w913391, w953812]
  rw [w667164, eval₂_comp_left, eval₂_map, w262202]
  congr 1
  funext l
  exact w023259 (φ := fun l : Fin 5 => (l, i)) (w103486 := w501759)
    (dep := w318461 d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem w237556 (w : w300491 p (Fin 5 × Fin d) K) (i : Fin d) (P : v129527 K w501759) :
    ev K (w318461 d) w (w584160 K i P) = ev K w501759 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (w652207 (w103486 := w501759) (dep := w318461 d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem w087600 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : v129527 K w501759} (hQ : Q ∈ w271546 p w501759 K (fun l => ω (l, i)) γ) :
    w584160 K i Q ∈ w271546 p (w318461 d) K ω γ :=
  w682818 (φ := fun l : Fin 5 => (l, i)) (w103486 := w501759) (dep := w318461 d)
    (fun _ => rfl) hQ

private theorem w360465 (i : Fin d) (l : Fin 5) :
    w584160 K i (w199037 p w501759 K (X l)) = w199037 p (w318461 d) K (X (l, i)) := by
  rw [w199037, w199037, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← w023259 (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (w103486 := w501759)
    (dep := w318461 d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem w851612 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (w439130.w783971 p K 2 k (w913391 σ G m0 i)).map (w584160 K i).toLinearMap ≤
      w439130.w783971 p K 2 k' (w953812 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (w405203 (fun j : Fin 2 => (j, i)) (w103486 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨w550806 (ω := 1) _ _ hA'.1,
        w682818 (ω := 1) _ (w579604 (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [w968919, w983618]
  exact (DFunLike.congr_fun (w652207 (w103486 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (w953812 σ G m0)) A).symm

private theorem w404583 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k w117922 : ℕ) (hk : w117922 ≤ k) (i : Fin d)
    {P : v129527 K w501759}
    (hP : P ∈ (Submodule.span K {w199037 p w501759 K (X 0) ^ (n + 1)} ⊔
      w439130.w783971 p K 2 w117922 (w913391 σ G m0 i)) * w271546 p w501759 K 1 w117922) :
    w584160 K i P ∈
      Submodule.span K {w199037 p (w318461 d) K (X (0, i)) ^ (n + 1)} *
          w271546 p (w318461 d) K 1 w117922 ⊔
        w439130.w783971 p K 2 k (w953812 σ G m0) * w271546 p (w318461 d) K 1 w117922 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {w199037 p w501759 K (X 0) ^ (n + 1)} ⊔
      w439130.w783971 p K 2 w117922 (w913391 σ G m0 i) ≤
      (Submodule.span K {w199037 p (w318461 d) K (X (0, i)) ^ (n + 1)} ⊔
        w439130.w783971 p K 2 k (w953812 σ G m0)).comap (w584160 K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, w360465]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (w851612 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (w584160 K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v w573381 =>
      Submodule.mem_comap.2 (w087600 (ω := 1) i w573381)) h2

end conj

theorem w874211 : w502628 := by
  intro a N d k p _ R _ σ G m0 z w796490 hτ hk hP
  classical
  choose P hP1 hP2 w169846 w368823 using hP
  set w117922 := w427858 a N
  set n := w687239 a N
  have w967363 : n + 1 ≤ w117922 := by simp only [w117922, n, w427858]; omega
  have hdk : (d : ℝ) * w117922 ≤ k :=
    mod_cast (Nat.mul_le_mul_right w117922 (by omega : d ≤ 2 * d)).trans hk
  have w068766 : (d : ℝ) * (2 * w117922) ≤ k := by
    exact_mod_cast (show d * (2 * w117922) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, w584160 (w702044 p) i (P i), ?_, ?_⟩
  · have w795580 : ∏ i, w584160 (w702044 p) i (P i) ∈ w271546 p (w318461 d) (w702044 p) 1 k :=
      w579604 (by simpa using hdk) (w923681 _ _ (fun _ => (w117922 : ℝ))
        fun i _ => w087600 (ω := 1) i (hP1 i))
    have hwt : ∏ i, w584160 (w702044 p) i (P i) ∈
        w271546 p (w318461 d) (w702044 p) (fun q => w796490 * w303618 a q.1) (d * n * w796490) := by
      refine w579604 (le_of_eq ?_) (w923681 _ _ (fun _ => w796490 * (n : ℝ)) fun i _ =>
        w087600 (ω := fun q => w796490 * w303618 a q.1) i
          (w988161 hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (w702044 p) {w199037 p (w318461 d) (w702044 p) (X (0, i)) ^ (n + 1)} ≤
          w271546 p (w318461 d) (w702044 p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : w199037 p (w318461 d) (w702044 p) (X (0, i)) ∈
          w271546 p (w318461 d) (w702044 p) 1 ((1 : ℕ) : ℝ) :=
        w270500.w123060 (w952297 (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using w539713 hx (n + 1)
    have hy := fun i : Fin d => w404583 σ G m0 n k w117922
      ((Nat.le_mul_of_pos_left w117922 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (w169846 i)
    have hβ : ((n + 1 : ℕ) : ℝ) + w117922 ≤ 2 * w117922 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ w117922 := by exact_mod_cast w967363
      linarith
    have key := (w627239 _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => w087600 (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have w137697 : ∏ i, w584160 (w702044 p) i (P i) ∈
        (Submodule.span (w702044 p) {(∏ i : Fin d, w199037 p (w318461 d) (w702044 p) (X (0, i))) ^
          (n + 1)} ⊔ w439130.w783971 p (w702044 p) 2 k (w953812 σ G m0)) *
          w271546 p (w318461 d) (w702044 p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (w579604 hdk), mul_le_mul' le_sup_right (w579604 w068766)]
    simp only [w439130.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w795580, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      w137697⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [w237556]; exact w368823 i

end w403962.w897473
