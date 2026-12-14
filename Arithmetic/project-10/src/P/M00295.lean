module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField Module w351061 Filter MvPolynomial

private lemma w692610 {R : Type*} [CommSemiring R] {s e : ℕ} (H : MvPolynomial (Fin s) R)
    (h : H.totalDegree ≤ e) : H.support ⊆ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin s => e) := by
  intro α hα
  refine Finset.mem_Iic.2 ((Finsupp.le_iff _ _).2 fun k hk => ?_)
  have h1 : α k ≤ α.sum fun _ n => n := by
    show α k ≤ ∑ j ∈ α.support, α j
    exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hk
  simpa using h1.trans ((le_totalDegree hα).trans h)

private lemma w760866 {s : ℕ} (S : Finset (Fin s →₀ ℕ)) {A : Type*} [CommRing A]
    (w : Fin s ⊕ (Fin s →₀ ℕ) → A) :
    aeval w (∑ α ∈ S, X (Sum.inr α) * rename Sum.inl (monomial α (1 : ℤ))) =
      ∑ α ∈ S, w (Sum.inr α) * ∏ k ∈ α.support, w (Sum.inl k) ^ α k := by
  simp [map_sum, aeval_rename, aeval_monomial, Finsupp.prod, Function.comp_def]

theorem w210121 : w462022 := by
  intro w727006 U J F _ _ 𝔸 K _ _ ι κ s T w513829 w472424 hind e
  classical
  obtain ⟨hq, -, -, -, hinj, -, w724196, -⟩ := w727006 U J F 𝔸
  have w135205 : ∀ᶠ i in U, 𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i hi
    simpa using hi
  have w632629 : ∀ᶠ i in U, 0 ≤ J i := w513829.eventually (eventually_ge_atTop 0)
  set S : Finset (Fin s →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin s => e)
  have hS : ∀ (R : Type) [CommSemiring R] (H : MvPolynomial (Fin s) R), H.totalDegree ≤ e → H.support ⊆ S :=
    fun _ _ H h => w692610 H h
  by_contra w713276
  obtain ⟨Q, w880091⟩ : ∃ Q : ℕ → ℕ → Prop, ∀ m i, Q m i ↔ ∃ H : MvPolynomial (Fin s) (F i), H.totalDegree ≤ e ∧
      (∀ α, ht (H.coeff α) ≤ 1 / ((m : ℝ) + 1) * J i) ∧ eval (fun k => 𝔸.val i (ι (T k))) H = 0 ∧ H ≠ 0 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hQ : ∀ m, ∀ᶠ i in U, Q m i := by
    intro m
    have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h : ¬ ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i), H.totalDegree ≤ e →
        (∀ α, ht (H.coeff α) ≤ 1 / ((m : ℝ) + 1) * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0 :=
      fun h' => w713276 ⟨_, hc, h'⟩
    filter_upwards [Ultrafilter.eventually_not.2 h] with i hi
    refine (w880091 m i).2 ?_
    by_contra hno
    apply hi
    intro H h1 h2 h3
    by_contra h4
    exact hno ⟨H, h1, h2, h3, h4⟩
  obtain ⟨m768693, hmi, w605777⟩ : ∃ m768693 : ℕ → ℕ, (∀ M : ℕ, ∀ᶠ i in U, M ≤ m768693 i) ∧ ∀ᶠ i in U, Q (m768693 i) i :=
    ⟨fun i => Nat.findGreatest (fun m => Q m i) ⌊J i⌋₊,
      fun M => by
        filter_upwards [hQ M, w513829.eventually (eventually_ge_atTop (M : ℝ))] with i h1 h2
        exact Nat.le_findGreatest (P := fun m => Q m i) (Nat.le_floor h2) h1,
      by
        filter_upwards [hQ 0] with i h0
        exact Nat.findGreatest_spec (P := fun m => Q m i) (Nat.zero_le _) h0⟩
  have hex : ∀ i, ∃ H : MvPolynomial (Fin s) (F i), Q (m768693 i) i → H.totalDegree ≤ e ∧
      (∀ α, ht (H.coeff α) ≤ 1 / ((m768693 i : ℝ) + 1) * J i) ∧ eval (fun k => 𝔸.val i (ι (T k))) H = 0 ∧ H ≠ 0 := by
    intro i
    by_cases h : Q (m768693 i) i
    · obtain ⟨H, hH⟩ := (w880091 _ _).1 h
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose H hH using hex
  have w107961 : ∀ᶠ i in U, (H i).totalDegree ≤ e ∧
      (∀ α, ht ((H i).coeff α) ≤ 1 / ((m768693 i : ℝ) + 1) * J i) ∧
      eval (fun k => 𝔸.val i (ι (T k))) (H i) = 0 ∧ H i ≠ 0 := by
    filter_upwards [w605777] with i hi
    exact hH i hi
  have hx : ∀ α, ∃ x : 𝔸.L, ∀ᶠ i in U, 𝔸.val i x = (H i).coeff α := by
    intro α
    refine 𝔸.complete (fun i => (H i).coeff α) 1 ?_
    filter_upwards [w107961, w632629] with i h1 h2
    refine (h1.2.1 α).trans (mul_le_mul_of_nonneg_right ?_ h2)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (m768693 i) : (0 : ℝ) ≤ m768693 i)]
  choose x hx using hx
  have w743474 : ∀ α, 𝔸.v665907 (x α) := by
    intro α ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    filter_upwards [hx α, w107961, w632629, hmi M] with i h1 h2 h3 h4
    rw [h1]
    refine (h2.2.1 α).trans (mul_le_mul_of_nonneg_right ?_ h3)
    refine le_trans ?_ hM.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h4 1)
  have hb : ∀ α, ∃ b ∈ κ, ι b = x α := fun α => w472424 _ (w743474 α)
  choose b w243715 w107966 using hb
  have hsupp : ∀ᶠ i in U, ∃ α ∈ S, (H i).coeff α ≠ 0 := by
    filter_upwards [w107961] with i hi
    obtain ⟨α, hα⟩ := ne_zero_iff.1 hi.2.2.2
    exact ⟨α, hS _ _ hi.1 (mem_support_iff.2 hα), hα⟩
  obtain ⟨α₀, w617061, hα₀⟩ : ∃ α ∈ S, ∀ᶠ i in U, (H i).coeff α ≠ 0 := by
    by_contra hno
    have h' : ∀ α ∈ S, ∀ᶠ i in U, ¬ (H i).coeff α ≠ 0 :=
      fun α hα => Ultrafilter.eventually_not.2 fun h => hno ⟨α, hα, h⟩
    obtain ⟨i, hi1, w264240⟩ := (((eventually_all_finset S).2 h').and hsupp).exists
    obtain ⟨α, hα, hne'⟩ := w264240
    exact hi1 α hα hne'
  have hx0 : x α₀ ≠ 0 := by
    intro h0
    obtain ⟨i, h1, h2, h3⟩ := ((hx α₀).and (hα₀.and w135205)).exists
    rw [h0, h3] at h1
    exact h2 h1.symm
  have w055743 : b α₀ ≠ 0 := fun h => hx0 (by rw [← w107966, h, map_zero])
  obtain ⟨P, w799076⟩ : ∃ P : MvPolynomial (Fin s) κ, P = ∑ α ∈ S, monomial α ⟨b α, w243715 α⟩ := ⟨_, rfl⟩
  have hP : P ≠ 0 := by
    intro hP0
    have h := congrArg (fun p : MvPolynomial (Fin s) κ => p.coeff α₀) hP0
    simp only [w799076, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', if_pos w617061] at h
    exact w055743 (by simpa using congrArg (fun y : κ => (y : K)) h)
  have hg : ι (aeval T P) = aeval (Sum.elim (fun k => ι (T k)) x)
      (∑ α ∈ S, X (Sum.inr α) * rename Sum.inl (monomial α (1 : ℤ))) := by
    rw [w760866, w799076, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [aeval_monomial, Finsupp.prod, map_prod, map_pow, w107966]
  have w579418 : aeval T P = 0 := by
    apply ι.injective
    rw [map_zero]
    apply hinj
    filter_upwards [w724196 _ (Sum.elim (fun k => ι (T k)) x)
        (∑ α ∈ S, X (Sum.inr α) * rename Sum.inl (monomial α (1 : ℤ))),
      (eventually_all_finset S).2 (fun α _ => hx α), w107961, w135205] with i h1 h2 h3 h4
    rw [h4, hg, h1, w760866]
    simp only [Sum.elim_inr, Sum.elim_inl]
    calc ∑ α ∈ S, 𝔸.val i (x α) * ∏ k ∈ α.support, 𝔸.val i (ι (T k)) ^ α k
        = ∑ α ∈ S, (H i).coeff α * ∏ k ∈ α.support, 𝔸.val i (ι (T k)) ^ α k :=
          Finset.sum_congr rfl fun α hα => by rw [h2 α hα]
      _ = eval (fun k => 𝔸.val i (ι (T k))) (H i) := by
          rw [eval_eq]
          exact (Finset.sum_subset (hS _ _ h3.1) fun α _ hα => by
            rw [notMem_support_iff.1 hα, zero_mul]).symm
      _ = 0 := h3.2.2.1
  exact hP (hind.eq_zero_of_aeval_eq_zero P w579418)

end w439130.V.w564828.v786994
