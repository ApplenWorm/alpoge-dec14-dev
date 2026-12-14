import P.M78864
import P.M34780
import Q.M85062
import Q.M63779
import Q.M31110
import P.M14500
import P.M89119
section

namespace w403962.w560503
open MvPolynomial w548559 w548559.w992120 in
private theorem w429640 {n q c m l : ℕ} (h : w524177.w516703 n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, v052606 B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, w423888 (w587820 p i) (l * T) (w548559.ev k (v089970 (B' b) (w548559.w317477 p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := w701961 (A := w548559.v174850 n m) (C := Option (Fin q) × w895908 p n m l c T)
    (k := k) (fun a => a.wt (w544706 p)) (fun cc => w499190 p n m l c T cc.2) hx0 hx1
    (by rw [w990455]; simpa [v296260] using hx)
    (fun cc a' => v152324 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => w648972 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * v152324 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨v185148 u, ⟨w284890 hu0, w087870 u, ?_, fun b i => w920545 (hsome b) i,
    fun b e i0 i => w845383 (B' b) e i0 i (w478423 (hsome b) i),
    fun b e i0 => w195994 (hsome b) e i0⟩, fun b i => w478423 (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w087870 u) hd
  have w974735 : ∀ i, a.wt (w587820 p i) ≤ (l + c) * T := fun i => by
    have := w920545 hnone i (v602423 a) (by rwa [v834731, w323136])
    rwa [w862201] at this
  rw [w862201, w680238]
  calc ∑ i, a.wt (w587820 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => w974735 i
    _ = n * ((l + c) * T) := by simp

end w403962.w560503

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem w704981 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem w151682 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := w704981 hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem w240193 (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def w375139 (w : σ → ℤ) : w548559.w560912 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem w644262 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (w375139 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def w807021 (p : ℕ) {ι : Type} {dep : ι → ℕ} : v973332 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def w590594 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : v973332 dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem w420055 (m N : ℕ) (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    w258180 p K m N w201609 = w548559.v089970 w201609 (w317477 p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [w258180, w548559.v089970, Matrix.mulVec, dotProduct, Matrix.map_apply, w548559.w220534, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem w282739 (m N : ℕ) (l : Fin N) :
    w548559.w265716 (w375139 K (w807021 p (dep := fun _ : Fin N => m + 1))) 1 m (w317477 p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), w644262, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem w583062 (m N : ℕ) (w201609 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : v973332 fun _ : Fin N => m + 1) :
    ((w258180 p K m N w201609 v.1.1).coeff v.1.2).IsWeightedHomogeneous (w807021 p) (w807021 p v) := by
  have h := w548559.w265716.v089970 (Φ := w375139 K (w807021 p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) w201609
    (fun l => w282739 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [w644262, one_mul] at h
  rw [w420055]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem w573409 (m N : ℕ) :
    w548559.w265716 (w375139 K (w590594 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (w317477 p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), w644262, zero_mul]
  have h := isWeightedHomogeneous_X K (w590594 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [w590594] using h

omit [Fact (Nat.Prime p)] in
private theorem w782718 (m N : ℕ) (i : Fin N) :
    w548559.w265716 (w375139 K (w590594 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (w317477 p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), w644262, one_mul]
  have h := isWeightedHomogeneous_X K (w590594 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [w590594, Fin.succ_ne_zero] using h

private theorem w491341 (m N : ℕ) (e : Fin N → ℕ) (v : v973332 fun _ : Fin N =>
    m + 1) :
    ((w486480 p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (w590594 p) (w807021 p v) := by
  have h := ((w573409 (K := K) (p := p) m N).pow (e v.1.1)).mul (w782718 m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [w644262, mul_zero, zero_add, one_mul] at h
  exact h

private theorem w898911 (m N : ℕ) (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : v129527 K fun _ : Fin N => m + 1) :
    ev K _ (w258180 p K m N w201609) (weightedHomogeneousComponent (w807021 p) n R) =
      weightedHomogeneousComponent (w807021 p) n (ev K _ (w258180 p K m N w201609) R) :=
  w151682 (w583062 m N w201609) n R

private theorem w499587 (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : v129527 K fun _ : Fin N => m
    + 1) :
    ev K _ (w486480 p K m N e) (weightedHomogeneousComponent (w807021 p) n R) =
      weightedHomogeneousComponent (w590594 p) n (ev K _ (w486480 p K m N e) R) :=
  w151682 (w491341 m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem w543522 {S : Type} [CommRing S] [Algebra K S] (φ : (v129527 K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : v129527 K fun _ : Fin N => m + 1) :
    φ (ev K _ (w258180 p K m N w201609) Q) =
      w548559.ev K (w548559.v089970 w201609 z) (rename (fun v : v973332 (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [w968919, w295993.w394340]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  rw [w420055]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (v129527 K fun _ : Fin N => m + 1) →+* S)
    (w548559.v089970 w201609 (w317477 p (fun _ : Fin N => m + 1) K) l)) = _
  rw [w548559.v252849 φ w201609 (w317477 p (fun _ : Fin N => m + 1) K) l]
  refine w548559.w325968 w201609 (fun i => w711854.w763967.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [w317477, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem w622712 [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (w548559.V N) K}
    (hP : w548559.v052606 B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      w548559.ev K (w548559.v089970 (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, w724196, hunit, hdvd⟩ := w548559.w724722 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact w724196 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have w292249 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have w694585 : ∀ a, w548559.w265716 Φ 0 m (W a) := fun a j _ => by rw [w292249, zero_mul]; exact w724196 _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := w548559.w786859.v233583 (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (w694585 u)
    (by rw [w292249, hu]) (fun i => w694585 _) (fun i => hunit _ (hy i)) (fun _ => w548559.w265716.v665726) hM
  have w167635 : (fun i => W (w548559.v089970 (B' b) (fun i => u ^ e i * y i) i)) =
      w548559.v089970 (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, w548559.v252849]
    congr 2
    funext i
    simp
  rw [← w167635, ← w548559.w968919 φ] at key
  exact key

variable (m N) in
private def w348110 : v973332 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def w886124 : (v129527 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (v129527 K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = w348110 m N then Polynomial.X else Polynomial.C (X v)

private theorem w671824 (Q : v129527 K fun _ : Fin (N + 1) => m + 1) : (w886124 K m N Q).eval (X (w348110 m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [w886124]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, w886124, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem w452612 {Q : v129527 K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ w886124 K m N Q)
    {a : v174850 fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (w348110 m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (w348110 m N) ^ M * R.eval (X (w348110 m N)) := by
    rw [← w671824 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (w348110 m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev w234569 : Type := FractionRing (v129527 K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def w992765 : (v129527 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (w234569 K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (v129527 K fun _ : Fin (N + 1) => m + 1) (w234569 K m
      N))).comp
    (w886124 K m N)

private theorem w344636 (Q : v129527 K fun _ : Fin (N + 1) => m + 1) :
    w992765 K m N Q = (w886124 K m N Q).map (algebraMap _ (w234569 K m N)) := rfl

private theorem w649653 {Q : v129527 K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ w992765 K m N Q) {a : v174850 fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (w348110 m N) := by
  refine w452612 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (w234569 K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem w035094 : w992765 K m N (X (w348110 m N)) = Polynomial.X := by
  rw [w344636, w886124, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem w386310 {v : v973332 fun _ : Fin (N + 1) => m + 1} (w573381 : v ≠ w348110 m N) :
    (w992765 K m N (X v)).eval 0 ≠ 0 := by
  rw [w344636, w886124, aeval_X, ite_eq_right w573381, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem w030236 {S : Type} [CommRing S] (φ : (v129527 K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (w317477 p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, w317477, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem w051462 [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : v129527 K fun _ : Fin N => m + 1}
    (hP : w548559.v052606 B' m μ₁ μ₂ T (rename (fun v : v973332 (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : v174850 fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (w348110 m N) := by
  refine w649653 ?_ ha
  have h1 := w543522 ((w992765 K m N).comp (ev K _ (w486480 p K m N e)))
    (fun i => WittVector.map (w992765 K m N : (v129527 K fun _ : Fin (N + 1) => m + 1) →+* (w234569 K m
        N)[X]) (w486480 p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, w695311]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (w992765 K m N : (v129527 K fun _ : Fin (N + 1) => m + 1) →+* (w234569 K
      m N)[X]) (w486480 p K m N e i)) =
      fun i => WittVector.map (w992765 K m N : (v129527 K fun _ : Fin (N + 1) => m + 1) →+* (w234569 K m
          N)[X]) (w317477 p _ K 0) ^ e i *
        WittVector.map (w992765 K m N : (v129527 K fun _ : Fin (N + 1) => m + 1) →+* (w234569 K m N)[X]) (w317477
            p _ K i.succ) := by
    funext i
    simp only [w486480, map_mul, map_pow]
  rw [h1, h2]
  refine w622712 hP b he ?_ fun i => ?_
  · rw [w030236]; exact w035094
  · rw [w030236]
    exact w386310 fun h => Fin.succ_ne_zero i (congrArg (fun w : v973332 (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem w927021 (a : v174850 fun _ : Fin N => m + 1) :
    Finsupp.weight (w807021 p) a = (w295993.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, w807021, w295993.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem w720814 (a : v174850 fun _ : Fin N => m + 1) :
    v957260 p 1 a = (Finsupp.weight (w807021 p) a : ℝ) / (p : ℝ) ^ m := by
  rw [w295993.w846341, w927021, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem w243549 (a : v174850 fun _ : Fin N => m + 1) :
    Finsupp.weight (w548559.w765952 p) (a.mapDomain fun v => v.1) = w295993.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [w295993.wt, Finsupp.weight_apply, w548559.w765952]

private theorem w162970 {K : Type} [Field K] {R : v129527 K fun _ : Fin N => m + 1}
    {a : v174850 fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : v973332 (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : v973332 (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem w905132 : w951290 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T w201609 _ hr hb hc' hm hT
  have hA := w524177.w713208 N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := w429640 hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K w201609
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (w807021 p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (w807021 p) n₀ Q, v957260 p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (w807021 p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine w423200.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [w720814, w720814, ha.2]
  · have h := hP.deg _ (w162970 ha₀)
    rw [w243549] at h
    rw [w295993.w846341, div_le_iff₀ hq]
    calc (w295993.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [w898911]
    refine w910113.2 fun a ha => ?_
    have hmem := w162970 (w240193 _ _ _ ha)
    rw [w543522 (rename fun v : v973332 (fun _ : Fin N => m + 1) => v.1) (w548559.w317477 p K)
      (fun i j hj => by simp only [w548559.w317477, WittVector.coeff_mk]; exact rename_X _ _) (w201609
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [w295993.w821036, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he w270717
    rw [w898911, w499587, w610794, mem_restrictSupport_iff]
    intro a ha
    have ha' := w240193 _ _ _ ha
    obtain ⟨i0, w802658⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero w802658) ((w270717 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (w051462 hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (w348110 m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end w403962.w560503
