import P.M00775
import P.M28137
import P.M04901
import P.M29515
import P.M40608

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w923489 {d n : ℕ} (l : Fin d) :
    Function.Injective (w520191 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have w610183 : j = j' := congrArg (fun v : v973332 (w158898 d n) => v.1.2) h
  subst w610183
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem w569072 {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : v174850 (w158898 1 n)) :
    w731930 p (mapDomain (w520191 l) J) l' = if l' = l then w731930 p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add J J' w513829 hJ' =>
    rw [mapDomain_add]
    simp only [w731930, map_add] at w513829 hJ' ⊢
    rw [w513829, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, w731930, w731930, Finsupp.weight_single, Finsupp.weight_single]
    have w573381 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [w520191, h, w573381]
    · simp [w520191, h, Ne.symm h]

private theorem w456614 {d n : ℕ} (p : ℕ) (l : Fin d) (b : v174850 (w158898 d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : w731930 p b l = 0 := by
  rw [w731930, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v w573381 => by simp [hb v w573381]

private theorem w792439 {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : v174850 (w158898 d n)) :
    v957260 p 1 a = ∑ l, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [w723958]
  simp

theorem w614769 : w280465 := by
  intro w525304 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ w494155
  by_contra w307765
  have w795580 : ∀ (z : Fin d → ℤ) a, a ∈ (v159054 _ K (w664217 p K z) Q).support → v957260 p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := w663388 ha
    refine le_trans ?_ (w606670.1 hQ q hq)
    rw [w792439, w792439]
    gcongr with l
    exact_mod_cast hle l
  have w842472 : ∀ (x y : v174850 (w158898 d n)) l, w731930 p (x + y) l = w731930 p x l + w731930 p y l :=
      fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ w892680 d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (v159054 _ K (w664217 p K z) Q).support,
        ∀ l ∈ S, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : w664217 p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [w664217]
      rw [h0, w540329, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 w307765
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, w552476, w333658, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := v159054 _ K (w664217 p K z) Q with hP
      set b : v174850 (w158898 d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : v174850 (w158898 1 n) := a.comapDomain (w520191 l) (w923489 l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v w573381 => by
        rw [hb, Finsupp.support_filter] at w573381
        exact (Finset.mem_filter.1 w573381).2
      have hab : a = b + mapDomain (w520191 l) I := by
        ext v
        by_cases w573381 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (w520191 l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext w573381.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg
              (fun v : v973332 (w158898 d n) => v.1.1 ≠ l) a (not_not.2 w573381),
            zero_add, mapDomain_apply_of_injective (w923489 l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos
              (fun v : v973332 (w158898 d n) => v.1.1 ≠ l) a w573381,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact w573381 (congrArg (fun v : v973332 (w158898 d n) => v.1.1) hw).symm
      obtain ⟨c, hc, w592256⟩ := w525304 p K d n l b hbl
      have w055339 : ∀ J : v174850 (w158898 1 n), w731930 p (mapDomain (w520191 l) J) l = w731930 p J 0 := fun J => by
        rw [w569072]
        simp
      have w001524 : ∀ (J : v174850 (w158898 1 n)) (l' : Fin d), l' ≠ l →
          w731930 p (mapDomain (w520191 l) J) l' = 0 :=
        fun J l' h => by
          rw [w569072]
          simp [h]
      have w860387 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ w271546 p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine w606670.2 fun J w513829 => ?_
        have hJ' : b + mapDomain (w520191 l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 w513829
        have h1 := w795580 z _ hJ'
        rw [w792439] at h1
        rw [w792439, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (w731930 p (b + mapDomain (w520191 l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [w842472, w456614 p l b hbl, w055339, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : w892680 1 n (d * M) = w892680 d n M := by
        simp only [w892680]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w892680 1 n (d * M)) ∧
          c P ∉ w084218 _ K (w664217 p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact w860387 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have w038838 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [w038838, w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, w230301, ← w592256] at hnot
      push Not at hnot
      obtain ⟨J, w513829, w707024⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (w520191 l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases w425870 : i = l
        · rw [w425870, Pi.add_apply, Pi.single_eq_same, w333658 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne w425870, add_zero]
          exact w552476 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, w333658 i hi.2]
      · have e : w664217 p K (z + Pi.single l (ω 0)) = w664217 p K (Pi.single l (ω 0)) + w664217 p K z := by
          funext i
          simp [w664217, add_comm]
        rw [e, w150186, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 w513829
      · rw [w842472]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, w456614 p l b hbl, zero_add, w055339]
          rw [w792439, Fin.sum_univ_one] at w707024
          exact w707024
        · have w713276 : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => w731930 p x l') hab
          simp only [w842472, w001524 _ l' w713276, add_zero] at e
          rw [w001524 _ l' w713276, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, w552476, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < v957260 p 1 a := w230301.1 (w494155 z w552476) a ha
  rw [w792439] at h2
  have h3 : ∑ l, (w731930 p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

theorem w932055 : w556550 := by
  intro w494155 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z
  refine w162881.2 fun I hI => ?_
  have w795580 : D p K I Q ∈ w271546 p dep K 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w892680 d n M) →
      D p K I Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) 1 θ :=
          fun ω h => w230301.2 fun a ha => by
    have h1 := w230301.1 (w080979 I (hω ω h)) a ha
    have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
        w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (w600693.w596062 p n K dep Ξ) (D p K I Q) ∈ w271546 p (w158898 d n) K 1 (M * θ) :=
    w606670.2 fun a ha => (w606670.1 (w600693.w288347 hn w943557 w795580) a ha).trans hN
  have h0 := w494155 d n M p hp K θ _ hθ hsub fun ω h => w600693.w314584 hn ω (hind ω h)
  rw [← w600693.w079847 hn z, h0, map_zero]

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w725456 (r n : ℕ) : Fintype.card (v973332 (w158898 r n)) = r * n := by
  let e : v973332 (w158898 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem w743196 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : v174850 (w158898 r (m + 1))) :
    (weight (fun v : v973332 (w158898 r (m + 1)) => p ^ v.1.2) a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, w269440, Pi.one_apply, one_mul, w158898]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w025775 : w906296 := by
  intro w095070 w007366 low p _ K _ _ _ r m N Q γ hN hp hQ hγ w054075
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w036682 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold w858573
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have w227398 : Q ∈ w271546 p _ K 1 (N : ℕ) := w606670.2 fun a ha => (w423200.1 hγ a ha).le.trans w054075
  obtain ⟨ρ, R, hρ, w221876, hRs, w806785, w551013⟩ :=
    w095070 p K r m Q N 1 (N + 1) hQ w227398 Nat.one_pos hN (by rw [mul_one]) w036682
  set w : v973332 (w158898 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have w675626 : w548576 w R (c * ρ) := by
    intro a ha
    have h1 := w606670.1 w551013 a ha
    have h2 := w743196 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, w736210, w391614, w852667, w089497⟩ := w007366 p (v973332 (w158898 r (m + 1))) K w _ _ R ρ c hρ w221876 hRs w806785 w675626
  have w944467 : ∀ a ∈ G.support, v957260 p 1 a ≤ w858573 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (v973332 (w158898 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (w089497 a ha)
    rw [w743196 p a, w725456, hc] at h1
    unfold w858573
    push_cast at h1 ⊢
    have h2 : v957260 p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 w736210
  set G' := w846084.comp p _ K (v957260 p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if v957260 p 1 a = v957260 p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', w846084.comp, coeff_weightedHomogeneousComponent]
    rfl
  have w369139 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have w141829 : G' ∈ w548977 p _ K 1 (v957260 p 1 a₀) := by
    refine w423200.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have w327009 : G' ∈ supported K {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at w391614 ⊢
    intro v w573381
    obtain ⟨d, hd, w624778⟩ := (mem_vars_iff_mem_support v).1 w573381
    exact w391614 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, w624778⟩)
  have w368741 : G' ∈ w652669 p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := w846084.w495690 (δ := v957260 p 1 a₀) hγ w852667 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (w652669 p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (w846084.w588131 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, w640775⟩ := low p K r m G' (v957260 p 1 a₀) w369139 w327009 w141829
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (w944467 a₀ ha₀)
  · rw [w640775]
    refine w846084.w531450 ?_ Q (w846084.w850731 w368741 I)
    push_cast
    linarith

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

section w084059
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def w084059 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem w740527 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (w084059 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [w084059, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem w128030 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    w084059 ℓ (F + G) = w084059 ℓ F + w084059 ℓ G := by
  ext b
  simp [w740527]

private theorem w675926 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    w084059 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [w740527, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem w392563 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    w084059 ℓ (map (algebraMap K L) F * G) = F * w084059 ℓ G := by
  classical
  ext b
  rw [w740527, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, w740527, ← Algebra.smul_def, map_smul, smul_eq_mul]

end w084059

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]

omit [Fact p.Prime] in
private theorem w198864 (R : Type) [Field R] (c : R) : w199037 p dep R (C c) = C c := by
  rw [w199037, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem w492580 (l : ι) :
    map (algebraMap K L) ((w317477 p dep K l).coeff 0) = (w317477 p dep L l).coeff 0 := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem w054521 (g : MvPolynomial ι K) :
    map (algebraMap K L) (w199037 p dep K g) = w199037 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [w199037, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [w199037, aeval_X, map_pow, w492580]

omit [Fact p.Prime] in
private theorem w652646 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    w084059 ℓ (w199037 p dep L h) = w199037 p dep K (w084059 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [w675926, e L c, e K (ℓ c), map_mul, map_mul, w198864, w198864]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← w054521, mul_comm, w392563, ← monomial_zero', w675926,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, w128030, hf, hg, w128030, map_add]

private theorem w859784 (ℓ : L →ₗ[K] K) {c : ℝ} {Q : v129527 K dep} {x : v129527 L dep}
    (hx : x ∈ w652669 p c (map (algebraMap K L) Q)) : w084059 ℓ x ∈ w652669 p c Q := by
  suffices h : ∀ G : v129527 L dep, w084059 ℓ (G * x) ∈ w652669 p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [w308340, mul_comm, w392563]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show w084059 ℓ (0 : v129527 L dep) = 0 by ext b; simp [w740527]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, w128030]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem w966926 : w815987 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ w054075
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ w548977 p _ L 1 γ := by
    rw [w548977, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' w054075
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨w084059 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← w740527, e]
    rfl
  · rw [w740527, e, map_zero]
  · rw [← w652646]
    exact w859784 ℓ hmem

end w439130.w846084

end

end

section

open MvPolynomial Finsupp w357961.w560388.w846893
noncomputable section
namespace w439130.w846084

theorem w160074 : w920640 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := w165295 hP hP0
  have w054075 : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := w606670.1 (w440543 h1) a ha
    rw [w423200.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, w767044, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ w054075
  refine ⟨h, δ, w767044, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (w202732 hγ (w952297 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := w307208 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

theorem w701910 : w917105 := by
  intro hc l
  have hpc : E.v692232.w215511 (E.v692232.w929975 + 2) (E.v692232.w053105 l) l :=
    E.v692232.w727035.w784449 _ _ _ (E.v692232.w727035.w162354 2 3 _ _ _ (E.v692232.w727035.w128818 2 4 E.v692232.w932599 E.v692232.w591178
      (by norm_num [E.v692232.w932599]) (by norm_num [E.v692232.w932599, E.v692232.w591178]) l))
  refine hc (E.v692232.w929975 + 2) (E.v692232.w053105 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end w439130.w846084

end

end
