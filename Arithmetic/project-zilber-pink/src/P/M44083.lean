module

public import P.M95839
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.v734797
open MvPolynomial w351061 w439130.V.w618655
open Fintype (card)

namespace w149990

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem w760236 {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, w217862, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← w217862, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem w308434 (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem w671457 (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := w760236 A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := w760236 (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def w248880 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem w607100 (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (w248880 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem w680234 (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (w248880 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (w248880 A e), w607100]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section w956067
variable {γ : Type}

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w897519 {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, v992012 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : v992012 (k * (g + k)) (A.submatrix r s).det := by
  have := (w951798 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem w307257 {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem w598709 {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (w248880 A e).map f = w248880 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem w251792 {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, v992012 g (A i j))
    (he : ∀ i, v992012 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, v992012 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, v992012 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have w190548 : ∀ i o, v992012 g (w248880 A e i o) := fun i o => by cases o <;> simp [w248880, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases w660186 : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have w570046 := (w680234 _ _).mp w660186
    rw [hj] at w570046
    obtain ⟨r, s, hrs⟩ := w671457 (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun w398963 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((w248880 A e).submatrix w398963.1 w398963.2).det, ⟨j, by omega, w897519 A hA r s⟩,
      by rwa [w307257], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, w897519 _ w190548 r' s'⟩, ?_⟩
      rw [w307257, w598709]
      by_contra h
      have := w308434 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [w660186, iff_true]
      rw [w680234]
      rw [w307257] at hμ
      have h1 := w308434 _ r s hμ
      have h2 : (w248880 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := w671457 _ (not_lt.mp h)
        apply h'
        rw [← w598709, ← w307257]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have w570046 : j + 1 ≤ (w248880 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [w680234, hj] at w660186
      omega
    obtain ⟨r, s, hrs⟩ := w671457 _ w570046
    refine ⟨((w248880 A e).submatrix r s).det, Finset.univ.image fun w398963 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix w398963.1 w398963.2).det, ⟨j + 1, by omega, w897519 _ w190548 r s⟩,
      by rwa [w307257, w598709], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, w897519 _ hA r' s'⟩, ?_⟩
      rw [w307257]
      by_contra h
      have := w308434 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [w660186, iff_false]
      rw [w680234]
      rw [w307257, w598709] at hμ
      have h1 := w308434 _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := w671457 _ (not_lt.mp h)
        apply h'
        rw [← w307257]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end w956067

section w173770
variable {ι κ : Type} [Fintype ι]

def w759223 {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem w135312 {b : ℕ} (a : ι → Fin b) (l : ι) : w759223 a l = a l := by
  simp [w759223]

theorem w928883 {b : ℕ} : Function.Injective (w759223 : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem w551137 {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, w759223 a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def w452908 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (w759223 ia.2) 1 * P ia.1).coeff (w759223 β)

def w075946 (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (w759223 β)

theorem w029123 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (w452908 N D P).map f = w452908 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, w452908, w452908, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem w596143 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (w075946 S D β) = w075946 T D β := by
  rw [w075946, w075946, ← coeff_map, map_one]

def w338076 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (w759223 α) (x (i, α))

theorem w961350 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (w452908 N D P).mulVec x β = (∑ i, w338076 x i * P i).coeff (w759223 β) := by
  simp only [Matrix.mulVec, dotProduct, w452908, Matrix.of_apply, w338076, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem w849810 {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (w759223 α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - w759223 α) = 0 := by
      by_contra w713276
      have hd := (Finsupp.le_degree l (s - w759223 α)).trans
        ((le_totalDegree (mem_support_iff.mpr w713276)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, w135312] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem w240301 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (w452908 N (N + g) P).mulVec x = w075946 K (N + g)) : ∑ i, w338076 x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := w551137 s hs
    rw [← w961350, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [w338076, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => w849810 (N := N) (hP i) α _ (l := l) (by omega)

theorem w579695 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    w338076 (N := N) (fun ia => (H ia.1).coeff (w759223 ia.2)) i = H i := by
  ext s
  simp only [w338076, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := w551137 s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (w928883 h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra w713276
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm w713276))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [w135312] at hl
      omega

end w173770

section System
variable {γ ι : Type}

def w392405 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def w697242 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem w334480 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (w392405 Q) = w697242 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [w392405, w697242]
  | add p q hp hq => simp only [w392405, w697242, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [w392405, w697242, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem w285849 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (w697242 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [w697242]
  | add p q hp hq => simp only [w697242, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [w697242, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem w988101 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (w697242 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [w697242, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section w721449
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem w986177 {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : v992012 g Q) (a : ι →₀ ℕ) :
    v992012 g ((w392405 Q).coeff a) :=
  (w951798 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((w951798 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem w095554 {M M' : ℕ} (h : M ≤ M') (g : ℕ) : w052668 M g ≤ w052668 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem w928568 (w790653 : v715517) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    w721449 Y c ↔ (fun β => aeval c (w075946 (ι := ι) (MvPolynomial γ ℤ) (w052668 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((w452908 (w052668 M g) (w052668 M g + g)
        fun i => w392405 (Y i)).map (aeval c)).col) := by
  set N := w052668 M g
  set P : κ → MvPolynomial ι Ω := fun i => w697242 c (Y i) with w799076
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (w988101 c (Y i)).trans (hY i)
  have w841431 : (w452908 N (N + g) fun i => w392405 (Y i)).map (aeval c) = w452908 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, w029123]
    simp only [w334480, w799076]
  have w619250 : (fun β => aeval c (w075946 (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = w075946 Ω (N + g) :=
    funext fun β => w596143 (aeval c).toRingHom _ β
  rw [w841431, w619250, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (w240301 P hP x hx)
    simp [w799076, w285849, hy] at h1
  · intro hx
    by_contra w050337
    apply hx
    obtain ⟨H, hH, hsum⟩ := w790653 Ω ι κ g P hP (by
      intro y
      by_contra w264725
      push Not at w264725
      apply w050337
      obtain ⟨w253539, hy0⟩ : ∃ w253539 : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ w253539 = y := by
        choose w253539 hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨w253539, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ w253539) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval w253539 p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨w253539, fun i => ?_⟩
      have h := w264725 i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, w799076,
        w285849] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (w759223 ia.2), funext fun β => ?_⟩
    rw [w961350]
    have hc : ∀ i, w338076 (N := N) (fun ia => (H ia.1).coeff (w759223 ia.2)) i = H i :=
      w579695 H fun i => (hH i).trans (w095554 hM g)
    simp only [hc, hsum]
    rfl

theorem w640347 {M g k : ℕ} (hk : k ≤ (w052668 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ w429958 M g - 1 := by
  unfold w429958
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have w462571 : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : w052668 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : w052668 M g ≤ B ^ (M + 3) := by
      rw [w052668, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc w052668 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (w052668 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := w462571 ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := w462571 ((M + 4) * M + 1)
    nlinarith
  have w728137 : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have w354342 : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) w354342
  omega

end w721449

end w149990

open w149990 in
theorem w866622 : w338804 := by
  intro w790653 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := w052668 M g
  have hA : ∀ β ia, v992012 g ((w452908 N (N + g) fun i => w392405 (Y i)) β ia) := by
    intro β ia
    simp only [w452908, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact w986177 (hY ia.1) _
    · exact (w951798 γ γ g g 0 0).2.1
  have he : ∀ β, v992012 g (w075946 (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [w075946, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (w951798 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (w951798 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, w104093, hR, w789555⟩ := w251792 g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have w948063 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, w586498 (w640347 (hk.trans hcard)) hμB, w104093, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨w586498 ((w640347 (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [w928568 w790653 hM Y w948063 c', w928568 w790653 hM Y w948063 c]
    exact not_congr (w789555 Ω' c' h1 h2)

end w439130.v734797
