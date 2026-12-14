import P.M05615
import P.M51915
import P.M35661
import P.M76538
import P.M93719
import P.M81211

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem w579604 {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem w207528 {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem w238759 {L : Type} (v : v973332 fun _ : L => m + 1) :
    w269440 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w269440]
  field_simp
  ring

private theorem w916480 {L : Type} (v : v973332 fun _ : L => m + 1) :
    w269440 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (w238759 v)

omit [Fact p.Prime] in
private theorem w840648 {L : Type} {dep : L → ℕ} (c : ℝ) (a : v174850 dep) :
    v957260 p (fun _ => c) a = c * v957260 p 1 a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w495299 (a : v174850 fun _ : w443265 ι φ s => m + 1) :
    v957260 p (w629505 (m + 1) k τ) a * (p : ℝ) ^ m = w223043 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260, w223043]
  | add a b ha hb => rw [w763942, add_mul, ha, hb, w223043, w223043,
      w223043, map_add, Nat.cast_add]
  | single v c =>
    have e : w629505 (m + 1) k τ v.1.1 = w931646 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [w629505, w931646]
    rw [w270500.w221478, w223043, Finsupp.weight_single, mul_assoc, mul_assoc,
      w238759, e, smul_eq_mul]
    push_cast
    rfl

private theorem w587509 {N : ℕ} {F : v129527 K fun _ : w443265 ι φ s => m + 1} :
    F ∈ w603586 p K (m + 1) k τ N ↔ F ∈ w271546 p _ K (w629505 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change w223043 p (m + 1) k τ a ≤ N ↔ v957260 p _ a ≤ _
  rw [le_div_iff₀ hp, w495299, Nat.cast_le]

omit [Fact p.Prime] in
private theorem w365030 {N : ℕ} {T : v129527 K fun _ : w443265 ι φ s => m + 1}
    (h : T ∈ w128963 p K (m + 1) k τ N) :
    w295700 K (m + 1) m.succ_pos T ∈ w603586 p K (m + 1) k τ N := by
  classical
  have key := (w548559.w178168 K fun v : v973332 (fun _ : w443265 ι φ s => m + 1) =>
      ((w931646 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).v912193 (w548559.w789809 _)
    (fun v => ((w931646 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => w295700 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [w295700, aeval_X]
      split_ifs
      · exact w548559.w957124 _ (Int.natCast_nonneg _) (w548559.w560912.one _)
      · exact w548559.w901833 _ v)
    fun a ha => by rw [w548559.w891024]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => w295700 K (m + 1) m.succ_pos (X v)) T =
      w295700 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := w548559.w731466.1 (e ▸ key) a ha
  rw [w548559.w891024] at this
  exact Int.ofNat_le.1 this

private theorem w540645 (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    w445442 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [w445442, Nat.ceil_le, w283026]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem w232990 {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : w940087 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def w351549 (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def w789523 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    w300491 p κ (v129527 K fun _ : κ ⊕ κ => m + 1) :=
  fun i => w317477 p _ K (.inl i) * w317477 p _ K (.inr i)

private theorem w692557 (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : v973332 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * w269440 p v)
      ((w789523 p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : v973332 fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [w317477, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [w789523, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => w403962.w735634 p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : v973332 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * w269440 p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : v973332 (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * w269440 p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (w916480 (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : v973332 fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem w508102 (ω : κ ⊕ κ → ℝ)
    (a : v174850 fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : v973332 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * w269440 p v)
      (ev K _ (w789523 p K m κ) (monomial a 1))
      (v957260 p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, w695311]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (w692557 (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, w916480]

private theorem w626471 {b : w300491 p κ (v129527 K fun _ : w443265 ι φ s => m + 1)}
    {r : w300491 p (w866719 κ φ s) (v129527 K fun _ : w443265 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ w603586 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : v174850 (fun _ : w443265 ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = w189267 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ w128963 p K (m + 1) k τ (e i * p ^ j))
    (a : v174850 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : v129527 K fun _ : w443265 ι φ s => m + 1)
      (a' : v174850 fun _ : w866719 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (w295700 K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        w295700 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ w128963 p K (m + 1) k τ N ∧
      v957260 p 1 a' = v957260 p (w351549 κ) a ∧ (N : ℝ) ≤ c * v957260 p 1 a * (p : ℝ) ^ m ∧
      β ∈ w271546 p _ K (w629505 (m + 1) k τ) (m * v957260 p 1 a) ∧
      β ∈ w271546 p _ K 1 (m * v957260 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : w443265 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : v129527 K fun _ : w443265 ι φ s => m + 1) ∈ w271546 p _ K ω x := fun ω x hx => by
    have h := w539713 (Q := (0 : v129527 K fun _ : w443265 ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact w579604 hx h
  have one' : ev K (fun _ : w866719 κ φ s => m + 1) r (monomial 0 1) ∈
      w128963 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : v174850 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [v957260], by simp [v957260], one _ (by simp [v957260]),
      one _ (by simp [v957260])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := hx
    obtain ⟨N', β', a'', f1, f2, w207706, w816711, w337210, w182488⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, w573381, rfl⟩ := w367133 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 w573381))
    · rw [w763942, w763942, w694113, w207706]
    · rw [w763942, Nat.cast_add]
      linarith
    · rw [w763942, mul_add]
      exact w294710 w574061 w337210
    · rw [w763942, mul_add]
      exact w294710 w727708 w182488
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := w238759 (p := p) v
    have h0 := (w267481 (p := p) v).le
    simp only [w270500.w221478 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : v129527 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, w695311]
    generalize w573381 : w269440 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := w587509.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [v957260, w351549],
        by rw [Nat.cast_zero]; positivity, h1,
        w606670.2 fun z hz => le_trans (le_of_eq ?_) (w606670.1 h1 z hz)⟩
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : v973332 fun _ : w866719 κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have w784294 : ev K (fun _ : w866719 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : v129527 K fun _ : w866719 κ φ s => m + 1) =
          X w from rfl, w695311, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [w784294, mul_one]; rfl, w784294 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [w270500.w221478, ← w573381]
        simp [w351549, w269440, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem w533432 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : v129527 (w080701.w702044 p) fun _ : ι => n}
    (hc : c ∈ w439130.w783971 p (w080701.w702044 p) n k (w630725 p n ρ)) {A : v129527
      (w080701.w702044 p) fun _ : ι => n}
    (hA : A ∈ w271546 p _ (w080701.w702044 p) 1 k) :
    w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (c * A) ∈
        w271546 p _ (w080701.w702044 p) (w629505 n k τ) (w108639 n k) ∧
      w460771 p (w080701.w702044 p) n k hn τ (w108639 n k)
          (w824519 (s := s) p (w080701.w702044 p) n k τ (c * A)) ∈
        w439130.w783971 p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u) *
          w271546 p _ (w080701.w702044 p) 1 (2 * (w108639 n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => w540645 (m + 1) k τ l (hτ l).2
  have w916862 : A ∈ w271546 p _ _ (fun l => (w445442 (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := w606670.2 fun a ha =>
    (w946431 (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [w840648]
      exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, w312707⟩ := w401167 (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := w916862)
  have fac := w626471 (r := w362266 (s := s) p (m + 1) k τ ρ u)
    (b := fun i => w658790 p _ (m + 1) (w940087 (w445442 (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (w232990 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => w801217 _ (m + 1) k τ _ hj)
    (fun i j hj => w548762 (m + 1) k τ ρ u i hj)
  have w654594 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      w108639 (m + 1) k := by
    have w857491 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := w857491 4 (by norm_num)
    have h3 := w857491 3 (by norm_num)
    have h4 := w857491 1 (by norm_num)
    rw [w108639, w283026]
    nlinarith
  have w641148 : k ≤ w871630 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [w871630]
    omega
  have w591823 := fun i j (hj : j < m + 1) =>
    w352183 (s := s) (φ := φ) (p := p) k τ ρ i hj
  have w088126 := fun i j (hj : j < m + 1) =>
    w609549 (s := s) (p := p) k τ ρ hn u i hj
  generalize w824519 (s := s) (φ := φ) p (w080701.w702044 p) (m + 1) k τ = Φ at dA w312707 w591823 ⊢
  generalize hz : (Sum.elim (fun i => w658790 (ι := ι) (φ := φ) (s := s) p
    (w080701.w702044 p) (m + 1) (w940087 (w445442 (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (w295700 (w080701.w702044 p) (m + 1) m.succ_pos).toRingHom
        (w362266 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (w080701.w702044 p) (fun _ : κ => m + 1) (w630725 p (m + 1) ρ)) =
      (ev (w080701.w702044 p) _ z).comp (ev _ _ (w789523 p (w080701.w702044 p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, w968919, w968919]
    refine DFunLike.congr_fun (w480998 fun i => ?_) Q
    have t := fun y => w920867 (K := w080701.w702044 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := w548559.w763967.2 fun j hj => w591823 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (w832543 p (w080701.w702044 p) (m + 1)) (v089293 (s := s)
          (w445442 (m + 1) k τ) (w940087 (w445442 (m + 1) k τ) (ρ i)) (ρ i))) :=
      w548559.w763967.2 fun j hj => by rw [← hz]; exact w088126 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [w300491.map, w789523] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p)
      fun _ : w443265 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ w271546 p _ _ (w629505 (m + 1) k τ) (w108639 (m + 1) k) ∧
        w460771 p _ (m + 1) k hn τ (w108639 (m + 1) k) (X * Φ A) ∈
          w439130.w783971 p _ (m + 1) (w871630 k) (w362266 (s := s) p (m + 1) k τ ρ u) *
            w271546 p _ _ 1 (2 * (w108639 (m + 1) k : ℝ)) :=
    ⟨(w271546 p _ _ (w629505 (m + 1) k τ) (w108639 (m + 1) k) ⊓
      (w439130.w783971 p _ (m + 1) (w871630 k) (w362266 (s := s) p (m + 1) k τ ρ u) *
        w271546 p _ _ 1 (2 * (w108639 (m + 1) k : ℝ))).comap
      ({ toFun := w460771 p _ (m + 1) k hn τ (w108639 (m + 1) k)
         map_add' := w505019 _
         map_smul' := w860489 _ } : _ →ₗ[w080701.w702044 p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← w512847, ← AlgHom.comp_apply, e]
  refine w207528 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine w207528 _ fun b hb => ?_
  have lo : v957260 p (w351549 κ) b = v957260 p 1 a :=
    (w508102 _ a (mem_support_iff.1 hb)).trans
      (by simp [w351549, w840648])
  have hi : v957260 p 1 b = 2 * v957260 p 1 a :=
    (w508102 1 a (mem_support_iff.1 hb)).trans
      (by rw [← w840648]; norm_num)
  have w350689 := w910113.1 hB.1 a ha
  have hak := w606670.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine w033666.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have w570428 : (m : ℝ) * v957260 p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have w812146 := (Nat.cast_le (α := ℝ)).2 w654594
  have w087246 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have w105579 : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 w812146 dA w312707
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * w108639 (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ w108639 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have w074350 : (N' : ℝ) / (p : ℝ) ^ m = w108639 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w247127 := w365030 e2
  have w187560 : β * Φ A ∈ w271546 p _ _ (w629505 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    w579604 (by linarith) (w294710 w574061 dA)
  rw [w512847, e1, mul_assoc]
  refine ⟨w579604 (by linarith) (w294710 (w587509.1 w247127) w187560), ?_⟩
  rw [w460771, Nat.add_sub_cancel, hN', w009251 w247127 (w587509.2 w187560),
    w970655 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨w910113.2 fun x hx => ?_, w606670.2 fun x hx => ?_⟩,
    rfl⟩ (w579604 ?_ (w663775 (w294710 w727708 w312707)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), w694113, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), w694113, lo]
    exact hak.trans (by exact_mod_cast w641148)
  · rw [Nat.add_sub_cancel]
    linarith

end w403962.w089526
