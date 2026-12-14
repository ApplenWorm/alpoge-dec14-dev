import P.M81817

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.Y
open MvPolynomial W K Filter
open w703024 (w048350)

theorem w774128 {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, w134706 X (d i)) : w134706 (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem w708526 {d : ℂ} {X : ℝ} (h : w134706 X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) w048350} {x : Fin e → ℂ}
abbrev w504903 (q : Fin e → MvPolynomial (Fin e) w048350) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (v156606 i (q i)).map (w337609 x)
theorem w283281 {i} (h : w337609 x (q i) ≠ 0) : (w504903 q x i).coeff 0 ≠ 0 := (w923951 _ x).trans_ne h
theorem w016688 {i} (h : w337609 x (q i) ≠ 0) : w504903 q x i ≠ 0 := fun z => w283281 h (by rw [z, Polynomial.coeff_zero])
theorem w318431 {i} (h : w337609 x (q i) ≠ 0) {r : ℂ} : r ∈ (w504903 q x i).roots ↔ w337609 (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (w016688 h), Polynomial.IsRoot, w702481]
theorem w227028 (i : Fin e) : (w504903 q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans w938581.1
theorem w995410 (i : Fin e) : (w504903 q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w227028 i))
theorem w553964 (fr : w964849) : w062234 := fun e n => by
  obtain ⟨c, h1⟩ := w972570 fr e n
  have p := (((v921748.const (e + 1)).mul (v921748.v011996.add (v921748.const 2))).mul v921748.v011996)
  replace p := ((p.add p).add (v921748.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((v921748.v011996.pow e).mul p).add p).add ((((v921748.const e).mul v921748.v011996).add (v921748.const 1)).mul v921748.v011996)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨w828684, w467260, w858269⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have w214124 : 0 ≤ X := hX ▸ by positivity
  have w236842 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right w858269
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 w467260).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.w455305 i).2.1
  have n1 := fun i => (h.w455305 i).1.1
  have w570428 := fun i => (h.w455305 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have w074350 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (w504903 q x i).roots := fun i c => (w318431 (n0 i)).2 (w570428 i _ c (by simp))
  let F := Fintype.piFinset fun i => (w504903 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ w022185 q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (w318431 (n0 i)))
  have hz : ∀ s ⊆ F, w134706 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (w774128 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (w995410 i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have w571971 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) w236842)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (w504903 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (w074350 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (w504903 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (w708526 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, w338520 (O := O.toSubring) (w283281 (n0 i)) (k i) _, (congrArg (· ∈ O) (w571971 _ i l)).mpr (neg_mem (k i _ (w074350 i l)))]
  · choose f m k using fun i => (w504903 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (w074350 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (w504903 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 w236842)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (w280611 (w283281 (n0 i)) ((w227028 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (w571971 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (w074350 i l)).trans t')]

end w581521.w632733.H.Y
