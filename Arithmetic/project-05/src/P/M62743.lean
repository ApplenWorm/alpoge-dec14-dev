module
public import P.M61311

@[expose] public section

noncomputable section

namespace w387988

open Polynomial Finset Real

private lemma w602597 {n : ℕ} (a b : Fin (n + 1) → ℤ) (Q : ℤ → (Fin n → ℤ) → Prop)
    [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma w650882 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma w033530 {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤ #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have w362322 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤ (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have w415429 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤ (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast w362322
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by exact_mod_cast hmul
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ w718960]; exact hmul'
  linarith

private lemma w192000 {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have w423081 : ∀ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (w033530 hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum w423081
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma w885604 {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma w376017 {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma w276102 {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  classical
  calc T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ))
      = ∏ _p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), T := (prod_const _).symm
    _ ≤ ∏ p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), p : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma w258631 {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ} (hη : 0 < η)
    (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := w276102 hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

theorem w675358 : w608174 := by
  classical
  intro w512847 n R G hR η hη
  obtain ⟨w954241, w370783, w110525⟩ := w512847 n R hR
  obtain ⟨m₀, hm₀⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  obtain ⟨C', w320015, w152917, w444656⟩ : ∃ C' : ℝ, w954241 ≤ C' ∧ |((R.coeff m₀ : ℤ) : ℝ)| ≤ C' ∧ 0 < C' :=
    ⟨max w954241 |((R.coeff m₀ : ℤ) : ℝ)|, le_max_left _ _, le_max_right _ _,
      lt_max_of_lt_right (abs_pos.2 (Int.cast_ne_zero.2 hm₀))⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ y, (g y).natDegree ≤ d :=
    ⟨_, fun y => by rw [hg]; exact natDegree_map_le⟩
  obtain ⟨M, D, w682920⟩ : ∃ (M : ℝ) (D : ℕ), ∀ (y : Fin n → ℤ) (X : ℝ), 1 ≤ X →
      (∀ i, |(y i : ℝ)| ≤ X) → |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ M * X ^ D :=
    ⟨_, _, fun y X hX hy => w376017 R y hX hy⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ N : ℤ, N ≠ 0 → ∀ X : ℝ, 1 ≤ X → M < X → |(N : ℝ)| ≤ M * X ^ D →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K :=
    ⟨_, fun N hN X hX hM h => w258631 hN hη hX hM h⟩
  refine ⟨4 * d * C' + 1, fun z hz => ?_⟩
  have w333658 : (0 : ℝ) < z := by exact_mod_cast hz
  refine ⟨max (M + 1) (max 1 ((z * (C' + 2 * K * d)) ^ (1 / η))), fun X hX a b hB => ?_⟩
  have w540962 : M < X := by linarith [le_max_left (M + 1) (max 1 ((z * (C' + 2 * K * d)) ^ (1 / η)))]
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) ((le_max_right _ _).trans hX)
  have w029736 : z * (C' + 2 * K * d) ≤ X ^ η := by
    have h1 : (z * (C' + 2 * K * d)) ^ (1 / η) ≤ X :=
      le_trans (le_max_right _ _) ((le_max_right _ _).trans hX)
    have hT : (0 : ℝ) ≤ z * (C' + 2 * K * d) := by positivity
    calc z * (C' + 2 * K * d) = ((z * (C' + 2 * K * d)) ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul hT, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  have hL : 0 < X ^ η := by positivity
  have w910240 : ∀ i, X ^ η ≤ ((b i - a i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : a 0 ≤ b 0 := by
    have h0 : (0 : ℝ) < ((b 0 - a 0 : ℤ) : ℝ) := hL.trans_le (w910240 0)
    have : (0 : ℤ) < b 0 - a 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, w842274⟩ : ∃ L : ℝ, ((b 0 - a 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (a 0) (b 0)) : ℝ) = h := ⟨_, rfl⟩
  have w998525 : L + 1 = h := by
    have e : ((#(Icc (a 0) (b 0)) : ℕ) : ℤ) = b 0 + 1 - a 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (a 0) (b 0)) : ℝ) = ((b 0 + 1 - a 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← w842274]; push_cast; ring
  have w430777 : X ^ η ≤ L := w842274 ▸ w910240 0
  have w262360 : 0 ≤ L := hL.le.trans w430777
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail a) (Fin.tail b) = s := ⟨_, rfl⟩
  have w046396 : (#(Icc a b) : ℝ) = h * #B' := by rw [w650882, hh, hB']
  have w423081 : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc a b | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := w602597 a b Q
    rw [hB'] at h1
    calc (#{x ∈ Icc a b | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, w928854⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have w706694 : ∀ p y, p.Prime →
      (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ) ≤ d * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg w262360 hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (a 0) (b 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((w928854 _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((b 0 - a 0 : ℤ) : ℝ) / p + 1) := w192000 hp hgm hab
        _ ≤ d * (L / p + 1) := by
            rw [w842274]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((w928854 _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨w309431, w595624⟩ : ∃ w309431 : (Fin n → ℤ) → Finset ℕ, ∀ y,
      w309431 y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w272274, w556976⟩ : ∃ w272274 : (Fin n → ℤ) → Prop, ∀ y, w272274 y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨w482878, w403273⟩ : ∃ w482878 : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, w482878 p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨w681898, w290141⟩ : ∃ w681898 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, w681898 t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ w309431 y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨w762839, w187120⟩ : ∃ w762839 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, w762839 t y ↔ ∃ p ∈ P, w482878 p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc a b | w272274 (Fin.tail x)} ∪
    {x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} ∪ {x ∈ Icc a b | w681898 (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, w042980, w718960, ⟨j, hj⟩, w139292⟩ := hx
    have hG : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      w885604 (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG] at w139292
    have w778286 := (w928854 p (x 0) (Fin.tail x)).2 ⟨hgm, w139292⟩
    by_cases w221876 : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (w556976 _).2 w221876⟩)
    by_cases w237598 : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (w187120 _ _).2 ⟨p, (hP p).2 ⟨hp, w042980, w237598⟩,
        (w403273 _ _ _).2 ⟨w718960, w778286⟩⟩⟩)
    · refine Or.inr ⟨hxB, (w290141 _ _).2 ⟨w221876, p, ?_, w778286⟩⟩
      rw [w595624, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 w718960, Int.natAbs_ne_zero.2 w221876⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 w237598)⟩
  have hA : (#{x ∈ Icc a b | w272274 (Fin.tail x)} : ℝ) ≤ C' * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | w272274 y} : ℝ) ≤ if w272274 y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | w272274 y} : ℝ) ≤ C' * #B' / X ^ η := by
      have h4 := w110525 (Fin.tail a) (Fin.tail b) (X ^ η) hL fun i => w910240 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => w556976 y]
      refine h4.trans ?_
      gcongr
    calc (#{x ∈ Icc a b | w272274 (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if w272274 y then h else 0 := w423081 (fun _ y => w272274 y) _ h2
      _ = #{y ∈ B' | w272274 y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ C' * #B' / X ^ η * h := by gcongr; rw [← w998525]; linarith
  have hSp : ∀ p ∈ P, (#{x ∈ Icc a b | w482878 p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, _, w237598⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 w237598
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have w725415 : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ C' * #B' / p := by
      by_cases w467552 : R.map (Int.castRingHom (ZMod p)) = 0
      · have hc : (p : ℤ) ∣ R.coeff m₀ := by
          have := congrArg (fun q => q.coeff m₀) w467552
          simp only [MvPolynomial.coeff_map, eq_intCast] at this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
        have hpc : (p : ℝ) ≤ |((R.coeff m₀ : ℤ) : ℝ)| := by
          have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₀) (Int.ofNat_dvd_left.1 hc)
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast h1
        calc (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ #B' := by
              exact_mod_cast card_filter_le _ _
          _ = p * #B' / p := by field_simp
          _ ≤ C' * #B' / p := by gcongr; exact hpc.trans w152917
      · have h4 := w370783 p (Fin.tail a) (Fin.tail b) hp w467552 fun i => hpX.trans (w910240 i.succ)
        rw [hB'] at h4
        refine h4.trans ?_
        gcongr
    have hy : ∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | w482878 p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then d * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (w706694 p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((w403273 _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((w403273 _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans w430777)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc a b | w482878 p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then d * (L / p + 1) else 0 :=
          w423081 (w482878 p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (d * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ C' * #B' / p * (d * (2 * h / p)) := by
          refine mul_le_mul w725415 (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg w262360 hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg w444656.le (Nat.cast_nonneg _)) hp0.le
      _ = 2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [w046396]; field_simp
  have hM : (#{x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} : ℝ) ≤ 4 * d * C' / z * #(Icc a b) := by
    have hsub : {x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc a b | w482878 p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (w187120 _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 2 / (z + 1) := sum_Ioo_inv_sq_le _ _
        _ ≤ 2 / z := by gcongr; linarith
    have hB0 : 0 ≤ 2 * d * C' * #(Icc a b) := by
      have := w444656.le
      positivity
    calc (#{x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc a b | w482878 p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * d * C' * #(Icc a b) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * d * C' * #(Icc a b) * (2 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 4 * d * C' / z * #(Icc a b) := by ring
  have w886819 : (#{x ∈ Icc a b | w681898 (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (d * (2 * h / X ^ η)) := by
    have w767044 : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
    have hnn : (0 : ℝ) ≤ d * (2 * h / X ^ η) := by positivity
    refine w423081 w681898 _ fun y hy => ?_
    by_cases w221876 : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((w290141 _ _).1 ht).1 w221876]
      simp only [card_empty, Nat.cast_zero]
      positivity
    have w793224 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((a i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ b i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(w309431 y) ≤ K := by
      rw [w595624]; exact hK _ w221876 X hX1 w540962 (w682920 y X hX1 w793224)
    have hsub : {t ∈ Icc (a 0) (b 0) | w681898 t y} ⊆
        (w309431 y).biUnion fun p => {t ∈ Icc (a 0) (b 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (w290141 _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (a 0) (b 0) | w681898 t y} : ℝ)
        ≤ ∑ p ∈ w309431 y, (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ w309431 y, (d : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [w595624, mem_filter] at hp
          refine (w706694 p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left w262360 hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(w309431 y) * (d * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (d * (2 * h / X ^ η)) := by gcongr
  have w767044 : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  calc (#({x ∈ Icc a b | w272274 (Fin.tail x)} ∪ {x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc a b | w681898 (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc a b | w272274 (Fin.tail x)} + #{x ∈ Icc a b | w762839 (x 0) (Fin.tail x)} +
          #{x ∈ Icc a b | w681898 (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ C' * #B' / X ^ η * h + 4 * d * C' / z * #(Icc a b) +
          ∑ y ∈ B', (K : ℝ) * (d * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) w886819
    _ ≤ (4 * d * C' + 1) / z * #(Icc a b) := by
        rw [sum_const, nsmul_eq_mul, w046396]
        have key : (C' + 2 * K * d) / X ^ η ≤ 1 / z := by
          rw [div_le_div_iff₀ hL w333658]; linarith
        have e : C' * #B' / X ^ η * h + #B' * (K * (d * (2 * h / X ^ η))) =
            (C' + 2 * K * d) / X ^ η * (h * #B') := by
          field_simp
        have e2 : (4 * d * C' + 1) / z * (h * #B') =
            4 * d * C' / z * (h * #B') + 1 / z * (h * #B') := by ring
        have w728137 : (C' + 2 * K * d) / X ^ η * (h * #B') ≤ 1 / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (by positivity)
        linarith

end w387988
