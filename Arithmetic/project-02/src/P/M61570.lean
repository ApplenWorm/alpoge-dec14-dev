import P.M55809
import P.M81211

noncomputable section
namespace w439130.D
open w357961.w560388.w846893 MvPolynomial
open w357961.w560388.w846893.w270500 (w405203 w023259 w682818 w772912)
open w357961.w080701 (w702044)

abbrev w025609 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def w500991 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : v129527 K w184290 →ₐ[K] v129527 K (w025609 d) :=
  rename (w405203 (fun l : Fin 5 => (l, i)) (w103486 := w184290) (dep := w025609 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w333856 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) : Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y := fun _ hQ => w333856 hQ h

theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w626846 (x y : ℝ) : w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

theorem w398150 {M M' N N' : Submodule K (v129527 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : v129527 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem w622983 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (hQ : Q ∈ w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * w271546 p dep K ω x * w271546 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact w398150 le_rfl (w626846 x y) h1

theorem w120390 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ w271546 p dep K ω x) (hQ : Q ∈ M * w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact w622983 M hQ hP

theorem w619949 (A B : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ A * w271546 p dep K ω x) (hQ : Q ∈ B * w271546 p dep K ω y) : P * Q ∈ (A * B) * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * w271546 p dep K ω x * (B * w271546 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact w398150 le_rfl (w626846 x y) h1

theorem w500730 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep} (hP : P ∈ M * w271546 p dep K ω x)
    (h : x ≤ y) : P ∈ M * w271546 p dep K ω y :=
  w398150 le_rfl (w579604 h) hP

theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w792403 {c γ : ℝ} (hc : 0 ≤ c) {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K (fun l => c * ω l) (c * γ) := by
  refine w606670.2 fun a ha => ?_
  have h1 := w606670.1 hQ a ha
  have e : v957260 p (fun l => c * ω l) a = c * v957260 p ω a := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem w627239 {α : Type} [DecidableEq α] (M : Submodule K (v129527 K dep)) (A : α → Submodule K (v129527 K dep))
    (y : α → v129527 K dep) {a b c e β : ℝ} (w195375 : e + a ≤ β) (w117257 : b ≤ β) (w877520 : c ≤ β)
    (hA : ∀ i, A i ≤ w271546 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * w271546 p dep K ω a ⊔ M * w271546 p dep K ω b) (hc : ∀ i, y i ∈ w271546 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ w271546 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * w271546 p dep K ω (S.card * a) ⊔ M * w271546 p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact w860551
    · have h1 : (1 : v129527 K dep) ∈ (1 : Submodule K (v129527 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (w860551 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨w615803, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => w333856 (w294710 (hA j hx) (w615803 hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v w573381 => w294710 (w615803 hu) w573381) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + y j * w838305 := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact w500730 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w500730 _ (w622983 M hy2 w442253)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
    · exact w500730 _ (w120390 M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem w652207 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (z : w300491 p ι S) :
    ev K w103486 (fun k => z (φ k)) = (ev K dep z).comp (rename (w405203 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, w695311, w695311]
  rfl

theorem w434257 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K w103486}
    (hQ : Q ∈ w360719 p w103486 K (fun k => ω (φ k)) γ) : rename (w405203 φ h) Q ∈ w360719 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ v957260 p ω _
  rw [w772912]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem w433610 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    w687699 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (w687699 G m0 q) := by
  fin_cases q
  · simp only [w687699, w118198, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [w687699]

theorem w446118 (i : Fin d) :
    (WittVector.map (p := p) (w500991 K i : v129527 K w184290 →+* v129527 K (w025609 d))).comp
      (WittVector.map (p := p) (C : K →+* v129527 K w184290)) = WittVector.map (p := p) (C : K →+* v129527 K (w025609 d)) := by
  ext x j
  simp [WittVector.map_coeff, w500991]

variable {R : Type} [CommRing R]

def w876048 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    w300491 p (Fin 2) (v129527 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (w317477 p w184290 K) (w687699 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def w863718 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    w300491 p (Fin 2 × Fin d) (v129527 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => w317477 p (w025609 d) K (l, q.2)) (w687699 G m0 q.1)

theorem w085001 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    w300491.map (w500991 K i : v129527 K w184290 →+* v129527 K (w025609 d)) (w876048 σ G m0 i) = fun j => w863718 σ G m0 (j, i) := by
  funext j
  simp only [w300491.map, w876048, w863718]
  rw [w433610, eval₂_comp_left, eval₂_map, w446118]
  congr 1
  funext l
  exact w023259 (φ := fun l : Fin 5 => (l, i)) (w103486 := w184290) (dep := w025609 d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem w711903 (w : w300491 p (Fin 5 × Fin d) K) (i : Fin d) (P : v129527 K w184290) :
    ev K (w025609 d) w (w500991 K i P) = ev K w184290 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (w652207 (w103486 := w184290) (dep := w025609 d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem w140926 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : v129527 K w184290}
    (hQ : Q ∈ w271546 p w184290 K (fun l => ω (l, i)) γ) : w500991 K i Q ∈ w271546 p (w025609 d) K ω γ :=
  w682818 (φ := fun l : Fin 5 => (l, i)) (w103486 := w184290) (dep := w025609 d) (fun _ => rfl) hQ

theorem w634881 (i : Fin d) (l : Fin 5) :
    w500991 K i (w199037 p w184290 K (X l)) = w199037 p (w025609 d) K (X (l, i)) := by
  rw [w199037, w199037, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← w023259 (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (w103486 := w184290) (dep := w025609 d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem w676920 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (w783971 p K 2 k (w876048 σ G m0 i)).map (w500991 K i).toLinearMap ≤ w783971 p K 2 k' (w863718 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (w405203 (fun j : Fin 2 => (j, i)) (w103486 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨w434257 (ω := 1) _ _ hA'.1, w682818 (ω := 1) _ (w333856 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [w968919, w085001]
  exact (DFunLike.congr_fun (w652207 (w103486 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (w863718 σ G m0)) A).symm

theorem w798563 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k w117922 : ℕ) (hk : w117922 ≤ k) (i : Fin d) {P : v129527 K w184290}
    (hP : P ∈ (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ G m0 i)) *
      w271546 p w184290 K 1 w117922) :
    w500991 K i P ∈ Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} * w271546 p (w025609 d) K 1 w117922 ⊔
      w783971 p K 2 k (w863718 σ G m0) * w271546 p (w025609 d) K 1 w117922 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ G m0 i) ≤
      (Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} ⊔ w783971 p K 2 k (w863718 σ G m0)).comap
        (w500991 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, w634881]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (w676920 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ G m0 i)) *
      w271546 p w184290 K 1 w117922 ≤ ((Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} ⊔
        w783971 p K 2 k (w863718 σ G m0)) * w271546 p (w025609 d) K 1 w117922).comap (w500991 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v w573381 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (w140926 (ω := 1) i w573381)
  exact h2 hP

end conj

theorem w566367 : w376296 := by
  intro a N d k p _ R _ σ G m0 z w796490 hτ hk hP
  classical
  choose P hP1 hP2 w169846 w368823 using hP
  have w967363 : v989661 a N + 1 ≤ w117922 a N := by unfold w117922; omega
  have w311751 : (d : ℝ) * w117922 a N ≤ k := by
    have : d * w117922 a N ≤ k := (Nat.mul_le_mul_right (w117922 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have w817030 : (d : ℝ) * (2 * w117922 a N) ≤ k := by
    have : d * (2 * w117922 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, w500991 (w702044 p) i (P i), ?_, ?_⟩
  · have w795580 : ∏ i, w500991 (w702044 p) i (P i) ∈ w271546 p (w025609 d) (w702044 p) 1 k := by
      refine w333856 (w923681 _ _ (fun _ => (w117922 a N : ℝ)) fun i _ => w140926 (ω := 1) i (hP1 i)) ?_
      simpa using w311751
    have hwt : ∏ i, w500991 (w702044 p) i (P i) ∈
        w271546 p (w025609 d) (w702044 p) (fun q => w796490 * wt a q.1) (d * v989661 a N * w796490) := by
      refine w333856 (w923681 _ _ (fun _ => w796490 * (v989661 a N : ℝ)) fun i _ =>
        w140926 (ω := fun q => w796490 * wt a q.1) i (w792403 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have w137697 : ∏ i, w500991 (w702044 p) i (P i) ∈
        (Submodule.span (w702044 p) {(∏ i : Fin d, w199037 p (w025609 d) (w702044 p) (X (0, i))) ^ (v989661 a N + 1)} ⊔
          w783971 p (w702044 p) 2 k (w863718 σ G m0)) * w271546 p (w025609 d) (w702044 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (w702044 p) {w199037 p (w025609 d) (w702044 p) (X (0, i)) ^ (v989661 a N + 1)} ≤
          w271546 p (w025609 d) (w702044 p) 1 ((v989661 a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : w199037 p (w025609 d) (w702044 p) (X (0, i)) ∈ w271546 p (w025609 d) (w702044 p) 1 ((1 : ℕ) : ℝ) :=
          w270500.w123060 (w952297 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using w539713 hx (v989661 a N + 1)
      have hy := fun i : Fin d => w798563 σ G m0 (v989661 a N) k (w117922 a N)
        ((Nat.le_mul_of_pos_left (w117922 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (w169846 i)
      have hc : ∀ i : Fin d, w500991 (w702044 p) i (P i) ∈ w271546 p (w025609 d) (w702044 p) 1 (w117922 a N : ℝ) :=
        fun i => w140926 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ w117922 a N := Nat.cast_nonneg _
      have w195375 : ((v989661 a N + 1 : ℕ) : ℝ) + w117922 a N ≤ 2 * w117922 a N := by
        have : ((v989661 a N + 1 : ℕ) : ℝ) ≤ w117922 a N := by exact_mod_cast w967363
        linarith
      have key := (w627239 _ _ _ w195375 (by linarith : (w117922 a N : ℝ) ≤ 2 * w117922 a N)
        (by linarith : (w117922 a N : ℝ) ≤ 2 * w117922 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (w579604 w311751 w573381))
        (Submodule.mul_le.2 fun u hu v w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (w579604 w817030 w573381))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w795580, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => w137697⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [w711903]; exact w368823 i

end w439130.D
