import P.M69338
import Q.M31110

open scoped BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem w784690 {σ : Type} (c : σ → ℕ) (a : v174850 (fun _ : σ => n)) :
    v957260 p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : v973332 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb =>
    simp only [v957260, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [v957260, Finsupp.weight_single, w269440, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem w827276 {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : v129527 K (fun _ : σ => n)}
    (h : Q ∈ (w548559.w178168 K fun v : v973332 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ w271546 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine w606670.2 fun a ha => ?_
  have h1 := w548559.w731466.1 h a ha
  rw [w548559.w891024] at h1
  have h2 : ((Finsupp.weight (fun v : v973332 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), w784690]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem w338186 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem w556516 {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def w289065 : w443265 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem w548680 (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    w548559.w265716 (p := p) (w548559.w178168 K u) 0 m
      (c : WittVector p (v129527 K (fun _ : w443265 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (v129527 K (fun _ : w443265 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* v129527 K (fun _ : w443265 ι φ s => n))]
  exact w548559.w789809 u _

omit [Fact p.Prime] in
private theorem w840509 (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K u) γ m (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with hj
  · exact w548559.w957124 u (h j hj) (w548559.w901833 u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem w265901 (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(w189267, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K u) γ m (w385398 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [w385398, WittVector.coeff_mk]
  split_ifs with hj
  · exact w548559.w957124 u (h j hj) (w548559.w901833 u _)
  · exact zero_mem _

private theorem w045725 (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : w548559.w265716 (w548559.w178168 K u) γ j (w385398 (ι := ι) (φ := φ) (s := s) p K n)) :
    w548559.w265716 (w548559.w178168 K u) (((n : ℤ) - 1) * γ) j
      (w658790 (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((w548680 u j _).mul (hν.pow i)).v712382 (zero_add _)).mono (w548559.w957124 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem w493115
    (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) (w954823 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : w548559.w265716 (w548559.w178168 K u) w954823 j (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l)))
    (hν : w548559.w265716 (w548559.w178168 K u) γ j (w385398 (ι := ι) (φ := φ) (s := s) p K n)) :
    (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l) * w658790 p K n m).coeff j ∈
      (w548559.w178168 K u).F ((w954823 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (w045725 u hγ m j hν)) j le_rfl

private theorem w517146 (k : ℕ) (τ : ι → ℝ)
    (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ) (G : v973332 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : v973332 (fun _ : ι => n), (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl v.1.1) *
      w658790 p K n (w445442 n k τ v.1.1)).coeff v.1.2 ∈ (w548559.w178168 K u).F (G v))
    (a : v174850 (fun _ : ι => n)) (c : K) :
    w824519 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (w548559.w178168 K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (v129527 K (fun _ : w443265 ι φ s => n)) c ∈
      (w548559.w178168 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact w548559.w789809 u c
  exact w548559.w560912.w380315 (w548559.w178168 K u) (w548559.w957124 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem w920908 (k : ℕ) (τ : ι → ℝ)
    (u : v973332 (fun _ : w443265 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(w189267, j), hj.2⟩ ≤ 0) (P : v129527 K (fun _ : ι => n)) :
    w824519 (s := s) (φ := φ) p K n k τ P ∈ (w548559.w178168 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := w517146 (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    w548559.w957124 u (le_of_eq (by simp))
      (w493115 u 0 le_rfl v.1.1 _ v.1.2
        (w840509 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (w265901 u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : v973332 (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem w784035 (k : ℕ) (τ : ι → ℝ) (w364621 : w443265 ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, w364621 (Sum.inl l) ≤ c l) (hg : w364621 w189267 ≤ g)
    (a : v174850 (fun _ : ι => n)) (c₀ : K) :
    w824519 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ w271546 p _ K (fun l => (w364621 l : ℝ))
      (v957260 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * v957260 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : v973332 (fun _ : w443265 ι φ s => n) → ℤ := fun v => ((w364621 v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : v973332 (fun _ : ι => n),
      (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl v.1.1) *
        w658790 p K n (w445442 n k τ v.1.1)).coeff v.1.2 ∈ (w548559.w178168 K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    w548559.w957124 u (le_of_eq (by push_cast; ring))
      (w493115 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (w840509 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (w265901 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := w827276 w364621 (w517146 k τ u _ hG a c₀)
  rw [w338186, w548559.w891024, w548559.w891024] at h
  refine w606670.2 fun b hb => (w606670.1 h b hb).trans (le_of_eq ?_)
  have w270133 := w784690 (p := p) c a
  have w349106 := w784690 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -w270133 - ((n : ℝ) - 1) * w349106

private theorem w803216 (hn : 0 < n) (m : ℕ) :
    (w658790 (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (w385398 (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [w385398]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, w658790, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem w548692 (k : ℕ) (τ : ι → ℝ) :
    (w824519 (s := s) (φ := φ) p K n k τ).comp (w199037 p (fun _ : ι => n) K) =
      (w199037 p (fun _ : w443265 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : w824519 (s := s) (φ := φ) p K n k τ ((w317477 p (fun _ : ι => n) K l).coeff 0) =
      (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (w317477 p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [w317477]
      rw [h0, h0, map_zero]
    · calc w824519 (s := s) (φ := φ) p K n k τ ((w317477 p (fun _ : ι => n) K l).coeff 0)
          _ = w824519 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (w317477 p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [w317477, hn]]
          _ = (w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l) *
              w658790 p K n (w445442 n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, w803216 hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem w838471 (hn : 0 < n) (P : v129527 K (fun _ : ι => n)) :
    w824519 (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (w727109 n hn) = 0} := by
  have h := w920908 (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (w727109 n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : v973332 (fun _ : w443265 ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : v973332 (fun _ : w443265 ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := w548559.w731466.1 h b hb
  rw [w556516] at h1
  change b (w727109 n hn) = 0
  omega

theorem w202460 (P : v129527 K (fun _ : ι => n)) :
    w824519 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K w404526 0 := by
  have h := w827276 (p := p) w289065
    (w920908 (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [w289065])
      (fun j hj => by simp [w289065, w189267]) P)
  have hω : ∀ l, w404526 (ι := ι) (φ := φ) (s := s) l ≤ (w289065 l : ℝ) := by
    rintro (l | _ | _) <;> simp [w404526, w289065]
  exact w606670.2 fun b hb => (w946431 hω b).trans ((w606670.1 h b hb).trans (by simp))

theorem w401167 {P : v129527 K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ w271546 p _ K 1 d) (he : P ∈ w271546 p _ K (fun l => (w445442 n k τ l : ℝ)) e) :
    w824519 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K (w629505 n k τ) (e + (n - 1) * d) ∧
      w824519 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := w784035 (s := s) (φ := φ) (p := p) (K := K) k τ
      (w931646 n k τ) (w445442 n k τ) 1 (fun l => le_rfl)
      (by simp [w931646, w189267]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, w629505 (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (w931646 n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [w629505, w931646]
    refine w606670.2 fun b hb => (w946431 hω b).trans ((w606670.1 h b hb).trans ?_)
    exact add_le_add (w606670.1 he a ha) (mul_le_mul_of_nonneg_left (w606670.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := w784035 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine w606670.2 fun b hb => (w606670.1 h b hb).trans ?_
    calc v957260 p 1 a + ((n : ℝ) - 1) * v957260 p 1 a = n * v957260 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (w606670.1 hd a ha) n.cast_nonneg

theorem w084693 (U : MvPolynomial ι ℤ) :
    w824519 (s := s) (φ := φ) p K n k τ (w199037 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      w199037 p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → w443265 ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (w548692 k τ) _

end

end w403962.w089526
