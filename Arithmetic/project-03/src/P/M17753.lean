module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

variable {k : Type*} [Field k] {a b : ℕ}

private theorem w872596 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (w439130.v447140.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w439130.v447140.wt]

def w207807 (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf w814908 : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (w439130.v447140.wt a b) n →
    wf + w814908 < n + a + b → h ∈ Ideal.span {f, g}

theorem w207807.symm {f g : MvPolynomial (Fin 2) k} {wf w814908 : ℕ}
    (H : w207807 a b f g wf w814908) : w207807 a b g f w814908 wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this

theorem w167217 {f g : MvPolynomial (Fin 2) k} {wf w814908 : ℕ} (hu : IsUnit f) :
    w207807 a b f g wf w814908 := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩

theorem w207807.mono {f g g' : MvPolynomial (Fin 2) k} {wf w814908 : ℕ}
    (H : w207807 a b f g' wf w814908) (hg' : g' ∈ Ideal.span {f, g}) : w207807 a b f g wf w814908 := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩

private theorem w121514 {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (w439130.v447140.wt a b) n) :
    weightedHomogeneousComponent (w439130.v447140.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra w713276
    exact hd (hh (Ne.symm w713276))

private theorem w795643 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (w439130.v447140.wt a b) n (A * f) = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).trans (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · exfalso
      have h1 := hf h0
      have h2 : Finsupp.weight (w439130.v447140.wt a b) d =
          Finsupp.weight (w439130.v447140.wt a b) x.1 + Finsupp.weight (w439130.v447140.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl

private theorem w009679 {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (w439130.v447140.wt a b) n (A * f) =
      weightedHomogeneousComponent (w439130.v447140.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (w439130.v447140.wt a b) d =
          Finsupp.weight (w439130.v447140.wt a b) x.1 + Finsupp.weight (w439130.v447140.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (w439130.v447140.wt a b) d =
          Finsupp.weight (w439130.v447140.wt a b) x.1 + Finsupp.weight (w439130.v447140.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]

private theorem w063937 {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (w439130.v447140.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [w009679 hf hn]
    exact I.mul_mem_left _ hfI
  · rw [w795643 hf (by omega)]
    exact I.zero_mem

theorem w207807.v229617 {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (w439130.v447140.wt a b) w₁)
    (H₁ : w207807 a b f g₁ wf w₁) (H₂ : w207807 a b f g₂ wf w₂) :
    w207807 a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (w439130.v447140.wt a b) n (A * f) +
      weightedHomogeneousComponent (w439130.v447140.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, w121514 hh]
  rw [hsplit]
  refine add_mem (w063937 _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [w009679 hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [w795643 hg₁ (by omega)]
    exact Ideal.zero_mem _

private theorem w873280 {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp

private theorem w809600 : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := w873280.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this

private theorem w614299 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (w439130.v447140.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [w873280]
  intro e he h0
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  have he1 : e = Finsupp.single (1 : Fin 2) (e 1) := by
    ext i
    fin_cases i <;> simp [h0]
  by_cases hed : Finsupp.single (1 : Fin 2) (n / b) = e
  · rw [if_pos hed, hed, sub_self] at he
    exact he rfl
  · rw [if_neg hed, sub_zero] at he
    have hw := hφ he
    rw [w872596, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]

private theorem w494043 (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (w439130.v447140.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := w614299 hb hφ
  rwa [h0, monomial_zero, sub_zero] at this

private theorem w930721 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (w439130.v447140.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [w872596] at this
  simpa using this

private theorem w685462 :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (w439130.v447140.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [w872596]; simp)

private theorem w193589 {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (w439130.v447140.wt a b) w) :
    g₁.IsWeightedHomogeneous (w439130.v447140.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (w439130.v447140.wt a b) d + a = w := by
    intro d hd
    have w713276 : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h w713276
    rw [map_add, w872596 (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun w713276 => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 w713276
    have := key d hd
    omega

private theorem w069832 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (w439130.v447140.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (w439130.v447140.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (w439130.v447140.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h

theorem w672090 (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf) (w636690 : ¬ X 0 ∣ f) :
    w207807 a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := w614299 hb hh
  obtain ⟨r, hr⟩ := w614299 hb hf
  have hc := w494043 hb hf w636690
  have hmf := w930721 hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := w930721 hh h0
      have hle : wf / b ≤ n / b := by
        by_contra hlt
        push_neg at hlt
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul, hnb, hmf] at this
        omega
      have hM : monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) = f - X 0 * r := by
        rw [← hr]
        ring
      have hsplit : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) =
          monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
              (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) *
            monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := by
        rw [monomial_mul, ← Finsupp.single_add, Nat.sub_add_cancel hle, div_mul_cancel₀ _ hc]
      have key : monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * f +
          -(monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * r) * X 0 ∈
          Ideal.span {f, X 0} := Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
      convert key using 1
      rw [hsplit, hM]
      ring
  rw [sub_eq_iff_eq_add.1 hq]
  refine add_mem ?_ hmem
  rw [mul_comm]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem w881865 (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf w814908 : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf) (hg : g.IsWeightedHomogeneous (w439130.v447140.wt a b) w814908)
    (hfg : IsRelPrime f g) (w636690 : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ w814908 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (w439130.v447140.wt a b) (w814908 - a) →
      IsRelPrime f g₂ → w207807 a b f g₂ wf (w814908 - a)) :
    w207807 a b f g wf w814908 := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := w193589 hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact w167217 (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := w207807.v229617 hf w685462 (w672090 hb hf w636690)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H

theorem w472968 (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf w814908 : ℕ}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf) (hg : g.IsWeightedHomogeneous (w439130.v447140.wt a b) w814908)
    (hfg : IsRelPrime f g) (w636690 : ¬ X 0 ∣ f) (w393345 : ¬ X 0 ∣ g) (hle : wf ≤ w814908)
    (IH : a ≤ w814908 → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (w439130.v447140.wt a b) (w814908 - a) →
      IsRelPrime f g₂ → w207807 a b f g₂ wf (w814908 - a)) :
    w207807 a b f g wf w814908 := by
  have hc := w494043 hb hf w636690
  have he := w494043 hb hg w393345
  have hmf := w930721 hf hc
  have hng := w930721 hg he
  have hmn : wf / b ≤ w814908 / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (w814908 / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (w814908 / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have w895881 : t.IsWeightedHomogeneous (w439130.v447140.wt a b) (w814908 - wf) := by
    have hw : (w814908 / b - wf / b) * b = w814908 - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [w872596]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (w439130.v447140.wt a b) w814908 := by
    have := w895881.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have w964816 : g'.IsWeightedHomogeneous (w439130.v447140.wt a b) w814908 := hg' ▸ w069832 hg htf
  have w639332 : g'.coeff (Finsupp.single (1 : Fin 2) (w814908 / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (w814908 / b) =
        Finsupp.single (1 : Fin 2) (w814908 / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (w814908 / b)) = g.coeff (Finsupp.single (1 : Fin 2) (w814908 / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact w167217 (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := w614299 hb w964816
    rwa [w639332, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (w881865 hb hf w964816 hrel w636690 hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩

theorem w344273 (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf w814908 : ℕ), wf + w814908 = N →
      f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf → g.IsWeightedHomogeneous (w439130.v447140.wt a b) w814908 →
      IsRelPrime f g → w207807 a b f g wf w814908 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf w814908 hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' w146670 : ℕ), wf' + w146670 < N →
      f'.IsWeightedHomogeneous (w439130.v447140.wt a b) wf' → g'.IsWeightedHomogeneous (w439130.v447140.wt a b) w146670 →
      IsRelPrime f' g' → w207807 a b f' g' wf' w146670 :=
    fun f' g' wf' w146670 hlt => IH _ hlt f' g' wf' w146670 rfl
  by_cases w636690 : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := w636690
    have w393345 : ¬ X 0 ∣ g := fun hd => w809600 (hfg ⟨f₁, hf₁⟩ hd)
    exact (w881865 hb hg hf hfg.symm w393345 hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases w393345 : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := w393345
    exact w881865 hb hf hg hfg w636690 hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf w814908 with hle | hle
  · exact w472968 hb hf hg hfg w636690 w393345 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (w472968 hb hg hf hfg.symm w393345 w636690 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm

theorem w889138 : w946769 := by
  intro p _ a b wf w814908 K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : w669257 p).IsWeightedHomogeneous (w439130.v447140.wt a b) (w439130.v447140.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [w872596]; fin_cases i <;> simp [w439130.v447140.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (w344273 ha hb _ f g wf w814908 rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩

end w439130.v447140.w851393
