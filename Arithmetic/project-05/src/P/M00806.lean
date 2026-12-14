module
public import P.M32514
public import P.M35996
public import P.M62317
public import P.M96679

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

namespace w907770

section w077964
variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w069857 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    w661807 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 (support_add (p := P) (q := Q)),
    w069857 (Finset.subset_union_left (s₂ := Q.support)),
    w069857 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem w396325 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

end w077964

variable {k : Type} [Field k] [NumberField k]

abbrev w528982 (k : Type) [Field k] [CharZero k] : w198150 where
  K := k
  τ := Empty
  y := Empty.elim
  indep := algebraicIndependent_empty_type

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

theorem w649717 {g : ℕ} {x : k} (hx : w536890 g fun _ : Unit => x) :
    w854558 g (w528982 k).y x :=
  w000244 (f := fun _ : Unit => (none : Option Empty)) (fun _ _ _ => rfl) hx

theorem v259755 {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hex : w536890 g fun _ : Unit => θ) : finrank ℚ k ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have w000881 : Polynomial.aeval θ p = 0 := by
    rw [Polynomial.aeval_def, hp, MvPolynomial.eval₂_const_pUnitAlgEquiv, ← MvPolynomial.aeval_def, hz]
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.pUnitAlgEquiv ℤ).injective).2 hH
  have w795580 : p.natDegree ≤ g := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hp, MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have h1 := le_totalDegree (mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at h1
    exact absurd (h1.trans hb.1) (by exact_mod_cast not_le.2 hN)
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have w190203 : p.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hp0
  have hdvd : minpoly ℚ θ ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rw [Polynomial.aeval_map_algebraMap, w000881])
  have h1 := IntermediateField.adjoin.finrank hint
  rw [hθ, IntermediateField.finrank_top'] at h1
  rw [h1]
  exact (Polynomial.natDegree_le_of_dvd hdvd w190203).trans (Polynomial.natDegree_map_le.trans w795580)

theorem w934832 {G : ℕ → ℕ} (hG : w767388 G) (hA : v074912.w353828 G) {g : ℕ} {θ : k}
    (hex : w536890 g fun _ : Unit => θ) : ∀ i, w854558 (G^[i + 1] g) (w528982 k).y (θ ^ i) := by
  have hθ : w854558 g (w528982 k).y θ := w649717 hex
  intro i
  induction i with
  | zero =>
    have h := (hA (w528982 k) g θ θ hθ hθ).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at h
    rw [pow_zero, zero_add, Function.iterate_one]
    exact h
  | succ i ih =>
    have h := (hA (w528982 k) (G^[i + 1] g) (θ ^ i) θ ih (w968506 (hG.w016201 _ _) hθ)).2.1
    rw [pow_succ, Function.iterate_succ_apply' G (i + 1) g]
    exact h

theorem w973442 {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (x : k) :
    ∃ a : Fin (finrank ℚ k) → ℚ, x = ∑ j, (a j : k) * θ ^ (j : ℕ) := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hn : (minpoly ℚ θ).natDegree = finrank ℚ k := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hθ, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    have h : x ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := hθ ▸ IntermediateField.mem_top
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  have hf : Polynomial.aeval θ (f %ₘ minpoly ℚ θ) = Polynomial.aeval θ f :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ θ)
  have w795580 : (f %ₘ minpoly ℚ θ).natDegree < finrank ℚ k :=
    hn ▸ Polynomial.natDegree_modByMonic_lt f (minpoly.monic hint) (minpoly.ne_one ℚ θ)
  refine ⟨fun j => (f %ₘ minpoly ℚ θ).coeff j, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hf, Polynomial.aeval_eq_sum_range' w795580, Finset.sum_range]
  simp [Rat.smul_def]

def w159579 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[g + 6] g

theorem w596152 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {g : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : w536890 g fun _ : Unit => θ) {x : k}
    (hx : logHeight₁ x ≤ g) : ∃ m : Fin (finrank ℚ k) → ℤ,
      ((2 ^ w159579 G g).factorial : k) * x = ∑ j, (m j : k) * θ ^ (j : ℕ) ∧
      ∀ j, (m j).natAbs ≤ (2 ^ w159579 G g).factorial * 2 ^ (w159579 G g + 1) := by
  classical
  set E := w528982 k
  set n := finrank ℚ k
  have hn : n ≤ g := v259755 hθ hex
  set g₂ := G^[g + 5] g
  have hS : w159579 G g = G g₂ := Function.iterate_succ_apply' G (g + 5) g
  rw [hS]
  have w462571 : ∀ j : Fin n, w854558 g₂ E.y (θ ^ (j : ℕ)) := fun j =>
    w968506 (hG.w324033 (by have := j.isLt; omega) le_rfl) (w934832 hG hT.1.1 hex j)
  have h7 : 7 * (g + 1) * (n + 1) ≤ g₂ := by
    have h2 : g + 1 ≤ G^[2] g := by have := hG.w877084 2 g; omega
    have h3 : 7 * (g + 1) ≤ G^[2 + 1] g := hG.v904578 (by have := hG.w397981 g; omega) h2
    have h4 : 7 * (g + 1) * (n + 1) ≤ G^[2 + 1 + 1] g := hG.v904578 h3 (hG.up (i := 2) (by omega) (by omega))
    exact hG.up h4 (by omega)
  have hxs : w854558 g₂ E.y x :=
    w968506 h7 (w649717 (w416947 hx))
  have w010605 : E.w889322 g₂ (Empty.elim : Empty → k) :=
    ⟨by simp [E, w528982], by simp, fun l => l.elim⟩
  have w625199 : E.w889322 g₂ (fun j : Fin n => θ ^ (j : ℕ)) :=
    ⟨by simp [E, w528982], by simpa using hn.trans (hG.w016201 _ _), w462571⟩
  obtain ⟨a, ha⟩ := w973442 hθ x
  have w477261 : x ∈ Submodule.span (gen (Empty.elim : Empty → k)) (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
    rw [ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : (a j : k) * θ ^ (j : ℕ) =
        (⟨(a j : k), SubfieldClass.ratCast_mem _ _⟩ : gen (Empty.elim : Empty → k)) • θ ^ (j : ℕ) := rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc, hsum⟩ := hT.1.2.2.2.2.2.1 E g₂ Empty (Fin n) Empty.elim (fun j => θ ^ (j : ℕ)) x w010605 w625199
    hxs w477261
  have hq : ∀ j, ∃ q : ℚ, c j = (q : k) := fun j => by
    have h := (hc j).1
    simp only [gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
      Set.mem_range] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  haveI : Unique (Option Empty) := ⟨⟨none⟩, fun o => by cases o with | none => rfl | some e => exact e.elim⟩
  have hm : ∀ j, ∃ m : ℤ, ((2 ^ G g₂).factorial : ℚ) * q j = m ∧
      m.natAbs ≤ (2 ^ G g₂).factorial * 2 ^ (G g₂ + 1) := fun j => by
    refine w218020 (σ := Option Empty) (K := k) ?_
    have h : (fun o : Option Empty => o.elim (c j) E.y) = fun _ => ((q j : ℚ) : k) := by
      funext o
      cases o with
      | none => exact hq j
      | some e => exact e.elim
    rw [← h]
    exact (hc j).2
  choose m hm1 w304552 using hm
  refine ⟨m, ?_, w304552⟩
  have hsum' : x = ∑ j : Fin n, (c j : k) * θ ^ (j : ℕ) := hsum
  rw [hsum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq j, ← mul_assoc]
  congr 1
  have h := congrArg (fun t : ℚ => (t : k)) (hm1 j)
  push_cast at h
  exact h

theorem w797177 {r g : ℕ} (p : MvPolynomial (Fin (r + 1)) k) (hp : p.totalDegree ≤ g) :
    p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ i, α i ≤ g := fun α hα i => by
    refine le_trans ?_ ((le_totalDegree hα).trans hp)
    by_cases hi : α i = 0
    · omega
    · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
  let f : (Fin (r + 1) →₀ ℕ) → (Fin (r + 1) → Fin (g + 1)) := fun α i => ⟨min (α i) g, by omega⟩
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ h => by
          ext i
          have h1 := congrArg (fun t => (t i : ℕ)) h
          simp only [f] at h1
          have := hle α hα i
          have := hle β hβ i
          omega
    _ = (g + 1) ^ (r + 1) := by simp

theorem w887169 {r : ℕ} (θ : k) (j : ℕ) (α : Fin (r + 1) →₀ ℕ) (c : ℤ) :
    aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X)
        (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      monomial α ((c : k) * θ ^ j) := by
  have h : (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      C c * X none ^ j * rename some (monomial α 1) := by
    rw [rename_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  rw [h, map_mul, map_mul, aeval_rename, map_pow, aeval_C, aeval_X]
  have h2 : ((fun o : Option (Fin (r + 1)) => o.elim (C θ) X) ∘ some) = (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) := rfl
  rw [h2, aeval_monomial, map_one, one_mul, Option.elim, eq_intCast,
    ← map_intCast (C : k →+* MvPolynomial (Fin (r + 1)) k), ← C_pow, monomial_eq, C_mul]

end w907770

open w907770 in
theorem w458053 : w907770 := by
  intro G G' w513829 hT g k _ _ θ r hθ hex hr
  classical
  have hG : w767388 G := w513829.1
  set s := w159579 G g
  set N := (2 ^ s).factorial
  set M := N * 2 ^ (s + 1)
  set n := finrank ℚ k
  have hn : n ≤ g := v259755 hθ hex
  have h1 : 2 ^ s ≤ G^[g + 7] g := hG.w089393 (i := g + 6) le_rfl
  have w729679 : N ≤ G^[g + 8] g := hG.v435866 h1
  have hlt : s < G^[g + 7] g := by
    rw [show g + 7 = (g + 6) + 1 from rfl, Function.iterate_succ_apply']
    exact hG.v269580 _
  have h2 : 2 ^ (s + 1) ≤ G^[g + 8] g := hG.w089393 (i := g + 7) (by omega)
  have w625586 : M ≤ G^[g + 9] g := hG.v904578 w729679 h2
  have w650350 : g + (g + 9) ≤ G^[g + 9] g := hG.w877084 (g + 9) g
  have w998494 : g * M ≤ G^[g + 10] g := hG.v904578 (i := g + 9) (by omega) w625586
  have w683248 : (g + 1) ^ (r + 1) ≤ G^[g + 10] g := hG.v049081 (i := g + 9) (by omega) (by omega)
  have w447799 : (g + 1) ^ (r + 1) * (g * M) ≤ G^[g + 11] g := hG.v904578 w683248 w998494
  have w832365 : g + 99 ≤ G^[99] g := hG.w877084 99 g
  have w723954 : G^[g + 11] g ≤ G' g := by
    refine (hG.w519721 (n := g + 11) (by omega)).trans ?_
    simpa using w513829.2 g
  have w783637 : g + (g + 11) ≤ G^[g + 11] g := hG.w877084 (g + 11) g
  have w413458 : g + g ≤ G' g := by omega
  refine ⟨N, Nat.factorial_ne_zero _, fun p hpd hph => ?_⟩
  have w639332 : ∀ α, logHeight₁ (p.coeff α) ≤ g := by
    intro α
    by_cases hα : α ∈ p.support
    · refine le_trans ?_ hph
      exact Finset.single_le_sum (f := fun β => logHeight₁ (p.coeff β)) (fun β _ => zero_le_logHeight₁ _) hα
    · rw [notMem_support_iff.1 hα, logHeight₁_zero]
      positivity
  choose m hm hmb using fun α => w596152 hG hT hθ hex (w639332 α)
  let q : MvPolynomial (Option (Fin (r + 1))) ℤ :=
    ∑ α ∈ p.support, ∑ j : Fin n, monomial (Finsupp.single none (j : ℕ) + α.mapDomain some) (m α j)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α hα => ?_)
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have h1 := le_totalDegree hα
    have h2 := j.isLt
    simp only [id] at h1 ⊢
    omega
  · show w661807 q ≤ 2 ^ G' g
    calc w661807 q ≤ ∑ α ∈ p.support, ∑ j : Fin n, (m α j).natAbs :=
          (w396325 _ _).trans (Finset.sum_le_sum fun α _ => (w396325 _ _).trans
            (Finset.sum_le_sum fun j _ => (w502933 _ _).le))
      _ ≤ ∑ _α ∈ p.support, ∑ _j : Fin n, M := Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => hmb α j
      _ = p.support.card * (n * M) := by simp
      _ ≤ (g + 1) ^ (r + 1) * (g * M) := Nat.mul_le_mul (w797177 p hpd) (Nat.mul_le_mul_right _ hn)
      _ ≤ G' g := w447799.trans w723954
      _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le
  · show aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q = C (N : k) * p
    have hα : ∀ α, ∑ j : Fin n, monomial α ((m α j : k) * θ ^ (j : ℕ)) = monomial α ((N : k) * p.coeff α) :=
      fun α => by rw [hm α, map_sum]
    simp only [q, map_sum, w887169, hα]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [C_mul_monomial]

end w387988.w430892
