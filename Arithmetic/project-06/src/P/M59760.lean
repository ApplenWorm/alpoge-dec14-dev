module

public import P.M46639

@[expose] public section

open Finset

namespace w357961

open w043413

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : w724855}

omit [∀ v, Fintype (X v)] in
theorem w451035.v500185 {S : (∀ v, X v) → ℚ} (h : w451035 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, w512847⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have w683248 : w857491 (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [w857491]
  have hz := w512847 fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [w683248] at hz
  simp only [w780338, w488702, mul_zero, w857491, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem w352419 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : w451035 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.w855058 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      w118812 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (w857491 k S) (w857491 k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := w271042 T
  refine ⟨r + v596482 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (w724855.w855058.v563462 (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have w532320 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (w323875 _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((w205747 ht k).trans (by gcongr; linarith))
    rw [w038163, Nat.cast_pow]
    refine (w205747 hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem w355524.w260364 {S T R : (∀ v, X v) → ℚ} (hA : w355524 T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : w451035 O S T) : w451035 O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := w352419 hT h0 h
  have hρ := w271042 R
  refine w451035.w520727 hTR (r + v596482 R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + v596482 R) (by linarith)).v873474
    ((O.w826954 1).v873474 (O.w826954 (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := w118812.v011456 (θ := θ) (acc := 0) (S := w857491 n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => w721853 n k S R)
    (c := fun _ => θ) (fun x => by simp [w182302, mul_sum])
    fun k => hA.w603904 hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (w703408 (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem w961801 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w663905 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (w542968 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (w377402 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, w451035 O (S i) (T i)) :
    w451035 O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, w451035 O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact w451035.w725465 (w961801 _ (hint _)) (by simpa using v949032.v419109 _)
    | insert j s hj ih =>
      refine ih.trans (w961801 _ (hint _)) ?_
      have w220781 : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := w961801 univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, w220781] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, w220781,
        piecewise_eq_of_notMem _ _ _ hj]
      refine w355524.w260364 ⟨fun v x => μ v x = some j, w377402 j, fun x hx v w573381 => ?_⟩ (hT j).1 (hT j).2
        (w961801 _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((w377402 i x hx v).symm.trans w573381))
      · exact Option.some_ne_none j (w573381.symm.trans (w542968 i x hx v))
  simpa using key univ

def w921824 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem w774117 : w356815 (w921824 o g S) S :=
  w356815.v121055 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [w921824, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem w544776 {z : ∀ v, Option ι × A v} (h : w921824 o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun w573381 => h (ite_eq_right fun w264725 => w573381 (w264725 v))

theorem w712076 (a : ∀ v, A v) : w921824 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem w909931 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, w451035 O (S i) (T i)) : w451035 O (∑ i, S i) (w264436 T) := by
  have hD : Integral (w264436 T) := Integral.w264436 fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact w451035.w725465 hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => w921824 none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => w921824 (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => w774117.v950772 (hT i).1
  have back : ∀ i, v949032 (T i) (T' i) := fun i =>
    v949032.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', w712076, Function.update_self]
  have main : w451035 O (∑ i, S' i) (∑ i, T' i) :=
    w663905 (fun _ z => z.1) (fun i => w774117.v950772 (hS i))
      (fun i => ⟨hT' i, (back i).v915263 (hT i).2⟩) (fun _ _ => w544776) (fun _ _ => w544776)
      fun i => ((h i).w551437 (hT' i) (back i)).w448415 (hT' i) w774117.v163401
  refine (main.w551437 hD (v949032.w482530 fun i => w774117.v163401)).w448415 hD ?_
  refine v949032.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', w712076]

theorem w624244 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, w451035 O (S i) (T i)) :
    w451035 O (∑ i, S i) (w264436 T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := w078311 (w795022 u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (w909931 (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).v391426 q).v391426 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem w260364 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : w451035 O S (w595371 (w472680 (A := Fin J) univ) T)) (h' : w451035 O S' (w595371 (w472680 (A := Fin J') univ) T)) :
    w451035 O (S + S') (w595371 (w472680 (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, w451035 O R (w595371 (w472680 (A := Fin 0) univ) T) → R = 0 := fun hR =>
    w451035.v500185 (Subsingleton.elim (w595371 (w472680 (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := w624244 (S := fun b => cond b S S') (T := fun b => w595371 (w472680 (A := A b) univ) T)
    (fun b => ⟨(w376850 _).w595371 hT, w085598 (w842208 _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.w551437 ((w376850 _).w595371 hT) (w356815.v163401 ?_)
  obtain ⟨D, hD, hres⟩ := w397512 fun b => w595371 (w472680 (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).v378646
  have hsplit : w264436 (fun b => w595371 (w472680 (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (w356815.v078602 fun p : Σ b, A b => hRT p.1 p.2).trans ((w314150 univ (by simp [A])).w595371 (w356815.v419109 T))

end OrderDual

end w357961
