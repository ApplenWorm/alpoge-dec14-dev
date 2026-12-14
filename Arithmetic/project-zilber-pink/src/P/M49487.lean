import Mathlib
import P.M36900

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section w523417
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]

theorem w263483 (i : σ) (l : List σ) (r : R) : w247045 x δ 𝔇 (i :: l) r =
    δ i (w247045 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) * w247045 x δ 𝔇 l r := by
  simp only [w247045, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem w882242 (r : R) : w247045 x δ 𝔇 [] r = r := rfl

theorem w485438 (h : w283858 V x δ 𝔇 d) (i l : σ) : δ i (x l) = if l = i then aeval x 𝔇 else 0 := by
  split_ifs with hl
  · subst hl; exact (h.w107538 l).2.1
  · exact (h.w107538 i).2.2 l hl

theorem w324333 (h : w283858 V x δ 𝔇 d) (a : σ) (q : MvPolynomial σ ℂ) :
    δ a (aeval x q) = aeval x (pderiv a q) * aeval x 𝔇 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, w485438 h, Derivation.leibniz]
    by_cases hn : n = a
    · subst hn
      simp [pderiv_X_self]
      ring
    · simp [hn, pderiv_X_of_ne hn]
      ring

theorem w075961 (a b : σ) (q : MvPolynomial σ ℂ) :
    pderiv a (pderiv b q) = pderiv b (pderiv a q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [pderiv_monomial]
      rw [tsub_right_comm (a := s)]
      congr 1
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hab, Ne.symm hab]
      ring
  | add p q hp hq => simp [hp, hq]

theorem w930881 (E : Derivation ℂ R R) (hE : ∀ l, E (x l) = 0) (p : MvPolynomial σ (⊤ : Subring ℂ)) :
    E (w399938 x ⊤ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [w399938, coe_eval₂Hom, eval₂_C, RingHom.comp_apply]
    exact E.map_algebraMap _
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, w399938, coe_eval₂Hom, eval₂_X] at hp ⊢
    rw [Derivation.leibniz, hE, hp]
    simp

theorem w973374 {A : Type} [CommRing A] (f : A →+* R) (E : Derivation ℂ R R) (hf : ∀ a, E (f a) = 0)
    (r : R) (p : Polynomial A) : E (p.eval₂ f r) = (Polynomial.derivative p).eval₂ f r * E r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz, hf, smul_zero, add_zero, Derivation.leibniz_pow,
      Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring
end w523417

section w391160
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]

theorem w202904 (h : w283858 V x δ 𝔇 d) (E : Derivation ℂ R R) (hE : ∀ l, E (x l) = 0) (r : R) : E r = 0 := by
  classical
  have : IsDomain R := h.dom.1
  have c1 := w930881 (x := x) E hE
  obtain ⟨p0, hm0, he0⟩ := h.dom.2 r
  have hex : ∃ n, ∃ p : Polynomial (MvPolynomial σ (⊤ : Subring ℂ)), p.Monic ∧ p.natDegree ≤ n ∧
      p.eval₂ (w399938 x ⊤) r = 0 := ⟨_, p0, hm0, le_rfl, he0⟩
  obtain ⟨p, hm, w795580, he⟩ := Nat.find_spec hex
  have w714195 : p.natDegree = Nat.find hex := le_antisymm w795580 (Nat.find_min' hex ⟨p, hm, le_rfl, he⟩)
  have w238992 := w973374 (w399938 x ⊤) E c1 r p
  rw [he, map_zero] at w238992
  rcases mul_eq_zero.mp w238992.symm with h1 | h1
  · exfalso
    set n := Nat.find hex with hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm (w714195.trans h0)
      rw [this, Polynomial.eval₂_one] at he
      exact one_ne_zero he
    · let c : MvPolynomial σ (⊤ : Subring ℂ) := MvPolynomial.C ⟨((n : ℂ))⁻¹, Subring.mem_top _⟩
      let q := Polynomial.C c * Polynomial.derivative p
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have w094685 : q.natDegree ≤ n - 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le p).trans (by omega))
      have w423175 : q.coeff (n - 1) = 1 := by
        simp only [q, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
        rw [Nat.sub_add_cancel hpos, ← w714195, hm.coeff_natDegree, one_mul, w714195]
        have e1 : ((n - 1 : ℕ) : MvPolynomial σ (⊤ : Subring ℂ)) + 1 = (n : MvPolynomial σ (⊤ : Subring ℂ)) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        have e2 : (n : MvPolynomial σ (⊤ : Subring ℂ)) = MvPolynomial.C (n : (⊤ : Subring ℂ)) := (map_natCast _ n).symm
        have w694113 : (⟨((n : ℂ))⁻¹, Subring.mem_top _⟩ : (⊤ : Subring ℂ)) * (n : (⊤ : Subring ℂ)) = 1 := by
          apply Subtype.ext
          simp [hnc]
        rw [e1, e2]
        show MvPolynomial.C _ * MvPolynomial.C _ = 1
        rw [← map_mul, w694113, map_one]
      have hq3 : q.eval₂ (w399938 x ⊤) r = 0 := by
        simp only [q, Polynomial.eval₂_mul, Polynomial.eval₂_C, h1, mul_zero]
      have := Nat.find_min hex (show n - 1 < n by omega)
      exact this ⟨q, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ w094685 w423175, w094685, hq3⟩
  · exact h1

theorem w593187 (h : w283858 V x δ 𝔇 d) (a b : σ) (r : R) : δ a (δ b r) - δ b (δ a r) =
    aeval x (pderiv a 𝔇) * δ b r - aeval x (pderiv b 𝔇) * δ a r := by
  let E : Derivation ℂ R R := ⁅δ a, δ b⁆ - (aeval x (pderiv a 𝔇) • δ b - aeval x (pderiv b 𝔇) • δ a)
  have hE : ∀ l, E (x l) = 0 := by
    intro l
    simp only [E, Derivation.sub_apply, Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
      w485438 h]
    split_ifs <;> simp [w324333 h]
  have := w202904 h E hE r
  simp only [E, Derivation.sub_apply, Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul] at this
  linear_combination this

theorem w153017 (h : w283858 V x δ 𝔇 d) (a b : σ) (l : List σ) (r : R) :
    w247045 x δ 𝔇 (b :: a :: l) r = w247045 x δ 𝔇 (a :: b :: l) r := by
  simp only [w263483, List.length_cons, Nat.cast_add, Nat.cast_one]
  have hc := w593187 h b a (w247045 x δ 𝔇 l r)
  have hab := w075961 a b 𝔇
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, w324333 h, hab, mul_zero,
    add_zero]
  linear_combination hc

theorem w979053 (h : w283858 V x δ 𝔇 d) {l l' : List σ} (hp : l.Perm l') : w247045 x δ 𝔇 l = w247045 x δ 𝔇 l' := by
  induction hp with
  | nil => rfl
  | cons a p ih => rw [w247045, w247045, ih, p.length_eq]
  | swap a b l => exact LinearMap.ext fun r => w153017 h a b l r
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem w982286 (h : w283858 V x δ 𝔇 d) (i : σ) (n : ℕ) : x i ^ n ∈ V n := by
  induction n with
  | zero => simpa using h.w779923.1
  | succ n ih => rw [pow_succ]; exact h.w779923.2.2 n 1 _ ih _ (h.w779923.2.1 i)

theorem w564660 (h : w283858 V x δ 𝔇 d) (μ : σ →₀ ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.w779923.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.w779923.2.2 _ _ _ (w982286 h a _) _ ih

theorem w770503 (h : w283858 V x δ 𝔇 d) (μ : σ →₀ ℕ) (c : ℂ) : aeval x (monomial μ c) ∈ V μ.degree := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have := w564660 h μ μ.support
  rw [Finsupp.degree_apply]
  simpa [Finsupp.prod] using this

theorem w209617 (h : w283858 V x δ 𝔇 d) (i : σ) : aeval x (pderiv i 𝔇) ∈ V d := by
  classical
  rw [as_sum 𝔇, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v w573381 => ?_
  rw [pderiv_monomial]
  by_cases w731994 : v i = 0
  · simp [w731994]
  · have w795580 : v.degree = d + 1 := by
      have := h.w396367.1 (mem_support_iff.mp w573381)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have : (v - Finsupp.single i 1).degree = d := by
      have h2 : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, w795580] at h3
      omega
    rw [← this]
    exact w770503 h _ _

theorem w630368 (h : w283858 V x δ 𝔇 d) (l : List σ) : ∀ k, ∀ r ∈ V k, w247045 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => intro k r hr; simpa [w882242] using hr
  | cons i l ih =>
    intro k r hr
    rw [w263483]
    have h1 := (h.w107538 i).1 _ _ (ih k r hr)
    have h2 := h.w779923.2.2 _ _ _ (w209617 h i) _ (ih k r hr)
    have e1 : k + (i :: l).length * d = k + l.length * d + d := by simp [List.length_cons]; ring
    have e2 : k + (i :: l).length * d = d + (k + l.length * d) := by simp [List.length_cons]; ring
    refine Submodule.sub_mem _ (e1 ▸ h1) ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (e2 ▸ h2)
end w391160

section w240307
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem w593045 (𝔭 : Ideal R) (W : Submodule ℂ R) (hh H : ℕ) (hle : hh ≤ H)
    (hW : ∀ f : Fin (hh + 1) → R, (∀ i, f i ∈ W) → ∃ a : Fin (hh + 1) → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) :
    ∃ Λ : R →ₗ[ℂ] Fin H → ℂ, ∀ g ∈ W, Λ g = 0 → g ∈ 𝔭 := by
  classical
  let Pm : Submodule ℂ W := (𝔭.restrictScalars ℂ).comap W.subtype
  have hrank : Module.rank ℂ (W ⧸ Pm) ≤ hh := by
    apply rank_le
    intro s hs
    by_contra hlt
    push Not at hlt
    have hc : hh + 1 ≤ Fintype.card s := by simpa using hlt
    let emb : Fin (hh + 1) ↪ s := (Fin.castLEEmb hc).trans (Fintype.equivFin s).symm.toEmbedding
    have hli : LinearIndependent ℂ (fun i : Fin (hh + 1) => ((emb i : s) : W ⧸ Pm)) :=
      hs.comp _ emb.injective
    choose g hg using fun i : Fin (hh + 1) => Submodule.Quotient.mk_surjective Pm ((emb i : s) : W ⧸ Pm)
    obtain ⟨a, ha, hsum⟩ := hW (fun i => (g i : R)) (fun i => (g i).2)
    apply ha
    funext i
    have w579418 : ∑ i, a i • ((emb i : s) : W ⧸ Pm) = 0 := by
      have : (∑ i, a i • g i) ∈ Pm := by
        show ((∑ i, a i • g i : W) : R) ∈ 𝔭
        simpa using hsum
      rw [← (Submodule.Quotient.mk_eq_zero Pm).mpr this]
      simp only [← hg]
      show _ = Pm.mkQ (∑ i, a i • g i)
      rw [map_sum]
      simp
    exact Fintype.linearIndependent_iff.mp hli a w579418 i
  have : Module.Finite ℂ (W ⧸ Pm) :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))
  have hfr : Module.finrank ℂ (W ⧸ Pm) ≤ H := (Module.finrank_le_of_rank_le hrank).trans hle
  let bQ := Module.finBasis ℂ (W ⧸ Pm)
  let ι : (W ⧸ Pm) →ₗ[ℂ] Fin H → ℂ :=
    (Function.ExtendByZero.linearMap ℂ (Fin.castLE hfr)) ∘ₗ bQ.equivFun.toLinearMap
  have hι : Function.Injective ι :=
    (Function.extend_injective (Fin.castLE_injective hfr) 0).comp bQ.equivFun.injective
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (ι ∘ₗ Pm.mkQ)
  refine ⟨Λ, fun g hg h0 => ?_⟩
  have h1 : (ι ∘ₗ Pm.mkQ) ⟨g, hg⟩ = 0 := by rw [← hΛ]; exact h0
  have h2 : Pm.mkQ ⟨g, hg⟩ = 0 := hι (by simpa using h1)
  have h3 := (Submodule.Quotient.mk_eq_zero Pm).mp h2
  simpa [Pm] using h3

theorem w093306 (𝔭 : Ideal R) (E : Submodule ℂ R) {I : Type} [Fintype I] (M H : ℕ) (hI : Fintype.card I ≤ M)
    (f : I → R →ₗ[ℂ] R) (hf : ∀ i, ∃ Λ : R →ₗ[ℂ] Fin H → ℂ, ∀ r ∈ E, Λ (f i r) = 0 → f i r ∈ 𝔭) :
    ∃ Λ : R →ₗ[ℂ] Fin (M * H) → ℂ, ∀ r ∈ E, Λ r = 0 → ∀ i, f i r ∈ 𝔭 := by
  classical
  choose w265920 w141110 using hf
  let e : I ↪ Fin M := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hI)
  let s : I → Fin H → Fin (M * H) := fun i b => finProdFinEquiv (e i, b)
  have hs : ∀ i, Function.Injective (s i) := by
    intro i b b' hb
    have := finProdFinEquiv.injective hb
    simpa using this
  refine ⟨∑ i, (Function.ExtendByZero.linearMap ℂ (s i)) ∘ₗ w265920 i ∘ₗ f i, fun r hr h0 i => ?_⟩
  refine w141110 i r hr ?_
  funext b
  have := congrFun h0 (s i b)
  rw [LinearMap.sum_apply, Finset.sum_apply] at this
  simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · rw [(hs i).extend_apply] at this
    simpa using this
  · intro i' _ hi'
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨b', hb'⟩
      have := finProdFinEquiv.injective hb'
      simp only [Prod.mk.injEq] at this
      exact hi' (e.injective this.1)
  · simp
end w240307

section w305366
theorem w657443 {σ : Type} [DecidableEq σ] (J : Finset σ) (l : List σ) (hl : ∀ a ∈ l, a ∈ J) :
    l.Perm (∑ i : J, Multiset.replicate (l.count (i : σ)) (i : σ)).toList := by
  rw [List.perm_iff_count]
  intro a
  rw [← Multiset.coe_count a ((∑ i : J, Multiset.replicate (l.count (i : σ)) (i : σ)).toList), Multiset.coe_toList,
    Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_coe_sort J (fun i => if i = a then l.count i else 0)]
  rw [Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · exact List.count_eq_zero.2 (fun h => ha (hl a h))

theorem w642621 : w155607 := by
  intro e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hR 𝔭 J h hmono w005232 hrk k j
  classical
  let I := {c : J → Fin j // ∑ i, (c i : ℕ) < j}
  let w : I → List (Fin (e + 1)) := fun c => (∑ i : J, Multiset.replicate (c.1 i : ℕ) (i : Fin (e + 1))).toList
  have hw : ∀ c, (w c).length < j := by
    intro c
    simp only [w, Multiset.length_toList, Multiset.card_sum, Multiset.card_replicate]
    exact c.2
  have hI : Fintype.card I ≤ j ^ J.card := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨Λ, hΛ⟩ := w093306 𝔭 (V k) (j ^ J.card) (h (k + j * d)) hI (fun c => w247045 x δ 𝔇 (w c)) (by
    intro c
    obtain ⟨Λ, hΛ⟩ := w593045 𝔭 (V (k + (w c).length * d)) (h (k + (w c).length * d)) (h (k + j * d))
      (hmono (Nat.add_le_add_left (Nat.mul_le_mul_right d (le_of_lt (hw c))) k)) (hrk _)
    exact ⟨Λ, fun r hr h0 => hΛ _ (w630368 hR (w c) k r hr) h0⟩)
  refine ⟨Λ, fun r hr h0 => ?_⟩
  have base : ∀ l : List (Fin (e + 1)), l.length < j → (∀ a ∈ l, a ∈ J) → w247045 x δ 𝔇 l r ∈ 𝔭 := by
    intro l hl w513829
    have w810971 : ∀ i : J, l.count (i : Fin (e + 1)) < j := fun i => lt_of_le_of_lt List.count_le_length hl
    let c : J → Fin j := fun i => ⟨l.count (i : Fin (e + 1)), w810971 i⟩
    have hp := w657443 J l w513829
    have hsum : ∑ i, (c i : ℕ) < j := by
      have := hp.length_eq
      simp only [Multiset.length_toList, Multiset.card_sum, Multiset.card_replicate] at this
      show ∑ i : J, l.count (i : Fin (e + 1)) < j
      omega
    have := hΛ r hr h0 ⟨c, hsum⟩
    rw [w979053 hR hp]
    exact this
  have main : ∀ m, ∀ l : List (Fin (e + 1)), l.length < j → l.countP (fun a => a ∉ J) = m →
      w247045 x δ 𝔇 l r ∈ 𝔭 := by
    intro m
    induction m with
    | zero =>
      intro l hl hc
      refine base l hl fun a ha => ?_
      have := List.countP_eq_zero.mp hc a ha
      simpa using this
    | succ m ih =>
      intro l hl hc
      obtain ⟨a, ha, haJ⟩ := List.countP_pos_iff.mp (by omega : 0 < l.countP (fun a => a ∉ J))
      have hp := List.perm_cons_erase ha
      set l' := l.erase a
      have hlen : l'.length + 1 = l.length := by simpa using hp.length_eq.symm
      have hc' : l'.countP (fun a => a ∉ J) = m := by
        have := hp.countP_eq (fun a => a ∉ J)
        rw [List.countP_cons_of_pos (by simpa using haJ)] at this
        omega
      have hg := w630368 hR l' k r hr
      have w677288 := ih l' (by omega) hc'
      have w513829 : ∀ i ∈ J, δ i (w247045 x δ 𝔇 l' r) ∈ 𝔭 := by
        intro i hi
        have h1 := ih (i :: l') (by simp; omega) (by rw [List.countP_cons_of_neg (by simpa using hi)]; exact hc')
        rw [w263483] at h1
        have : δ i (w247045 x δ 𝔇 l' r) = (δ i (w247045 x δ 𝔇 l' r) - ((l'.length : R) * aeval x (pderiv i 𝔇)) *
            w247045 x δ 𝔇 l' r) + ((l'.length : R) * aeval x (pderiv i 𝔇)) * w247045 x δ 𝔇 l' r := by ring
        rw [this]
        exact 𝔭.add_mem h1 (𝔭.mul_mem_left _ w677288)
      have w865852 := w005232 _ _ hg w677288 w513829 a
      rw [w979053 hR hp, w263483]
      exact 𝔭.sub_mem w865852 (𝔭.mul_mem_left _ w677288)
  intro l hl
  exact main _ l hl rfl
end w305366

end w581521.w873567
