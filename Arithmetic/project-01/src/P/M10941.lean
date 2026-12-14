import P.M96041

noncomputable section

open MvPolynomial

namespace w675311.B.v739701

variable {N d c : ℕ} {J A B : Type} [CommRing A] [CommRing B]

abbrev w463224 (N d : ℕ) : Type := (Finset.univ : Finset (Fin N)).finsuppAntidiag d
abbrev U (J : Type) (N d : ℕ) : Type := MvPolynomial (J × w463224 N d) ℤ
def v657442 (d : ℕ) (G : J → v288669 N A) : U J N d →+* A := eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2.1
def w357546 (x : J × w463224 N d → A) (j : J) : v288669 N A := ∑ α, monomial α.1 (x (j, α))
def w354531 (c : ℕ) (G : J → v288669 N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → v288669 N A := Sum.elim G fun p => v015178 G p.1 p.2

theorem w354405 (x : J × w463224 N d → A) (j : J) : (w357546 x j).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun α _ =>
  isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 α.2).1)
theorem w954424 (f : A →+* B) (x : J × w463224 N d → A) {G : J → v288669 N B} (h : ∀ j, (G j).IsHomogeneous d) (e : ∀ u, f (x u) = (G u.1).coeff u.2.1) : w910061 f (w357546 x) = G :=
  funext fun j => by
    simp only [w910061, w357546, map_sum, map_monomial, e]
    rw [Finset.sum_coe_sort _ fun α => monomial α ((G j).coeff α)]
    refine (Finset.sum_subset (fun α m => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩) fun α _ m => by
      rw [notMem_support_iff.1 m, map_zero]).symm.trans (G j).as_sum.symm
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h j (mem_support_iff.1 m)
theorem w666946 (f : A →+* B) (G : J → v288669 N A) : v657442 d (w910061 f G) = f.comp (v657442 d G) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [v657442, w910061, coeff_map]

variable [Fintype J] (k : w566127)
include k
theorem w460035 {G : J → v288669 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : map (v657442 d G) (w354531 c (w357546 X) j) = w354531 c G j := by
  have e : w910061 (v657442 d G) (w357546 X) = G := w954424 _ _ h fun u => by simp [v657442]
  rcases j with j | p
  · exact congrFun e j
  · exact (((k.gen N _ J (w357546 X)).2.2.2 A (v657442 d G)).2.1 c p.1 p.2).symm.trans (congrArg (v015178 · p.1 p.2) e)
theorem w249754 {K : Type} [Field K] (φ : A →+* K) {G : J → v288669 N A} (h : ∀ j, (G j).IsHomogeneous d) (x : Fin N → K) :
    w662836 (gen (w354531 c (w357546 X))) (φ.comp (v657442 d G)) x ↔ w662836 (gen G) φ x ∧ ∀ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (v015178 G ι κ) = 0 := by
  rw [((k.gen N _ _ _).1 K _ x).1, ((k.gen N A J G).1 K φ x).1]
  simp only [← eval₂_map, w460035 k h]
  simp only [w354531, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

omit k [Fintype J] in
theorem bound {σ : Type} (q : v288669 N (MvPolynomial σ ℤ)) : ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (ρ : MvPolynomial σ ℤ →+* ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ u, ‖ρ (X u)‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ R) → ‖eval x (map ρ q)‖ ≤ C * R ^ D := by
  obtain ⟨q, rfl⟩ := (sumRingEquiv ℤ (Fin N) σ).surjective q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨‖(a : ℂ)‖, 0, norm_nonneg _, fun ρ R x _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, D, a, h⟩ := hp
    obtain ⟨C', D', a', h'⟩ := hq
    refine ⟨C + C', D + D', add_nonneg a a', fun ρ R x r u v => ?_⟩
    rw [map_add, map_add, map_add, add_mul]
    exact norm_add_le_of_le ((h ρ R x r u v).trans (w971503.v505362.mono r a le_rfl (Nat.le_add_right _ _))) ((h' ρ R x r u v).trans (w971503.v505362.mono r a' le_rfl (Nat.le_add_left _ _)))
  | mul_X p i hp =>
    obtain ⟨C, D, a, h⟩ := hp
    refine ⟨C, D + 1, a, fun ρ R x r u v => ?_⟩
    rw [map_mul, map_mul, map_mul, norm_mul, pow_succ, ← mul_assoc]
    refine mul_le_mul (h ρ R x r u v) ?_ (norm_nonneg _) (by positivity)
    rcases i with i | i
    · exact (congrArg (fun w => ‖eval x (map ρ w)‖) (sumRingEquiv_X_inl ℤ _ σ i)).trans_le (by simpa using v i)
    · exact (congrArg (fun w => ‖eval x (map ρ w)‖) (sumRingEquiv_X_inr ℤ _ σ i)).trans_le (by simpa using u i)

theorem v044035 (N c d : ℕ) (J : Type) [Fintype J] : ∃ T : Finset (U J N d), (∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → v288669 N L), (∀ j, (G j).IsHomogeneous d) →
    ((∃ G₀ : J → v288669 N O, w910061 O.subtype G₀ = G ∧ v589840 c G₀) ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ t : T, O.valuation (v657442 d G t) = 1)) ∧
    ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (t : T) (G : J → v288669 N ℂ) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R → (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ v439092 G, ‖x‖ = 1 →
      ∃ (ι : Fin c → J) (κ : Fin c → Fin N), ‖v657442 d G t‖ ≤ B * R ^ e * ‖eval x (v015178 G ι κ)‖ := by
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {u : U J N d | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : v288669 N (U J N d)) * X l ^ e ∈ gen (w354531 c (w357546 X))}).1
    (IsNoetherian.noetherian (Submodule.span (U J N d) _))
  choose w713276 m hm using fun t : T => hT t.2
  refine ⟨T, fun L _ O G hG => ⟨?_, fun ⟨hO, t, w573381⟩ => ?_⟩, ?_⟩
  · rintro ⟨G₀, rfl, hR⟩
    have h₀ : ∀ j, (G₀ j).IsHomogeneous d := fun j => (hG j).of_map Subtype.val_injective
    refine ⟨fun j α => by rw [w910061, coeff_map]; exact ((G₀ j).coeff α).2, ?_⟩
    obtain ⟨u, e, hu, he⟩ := k.w721993 N (U J N d) _ (IsLocalRing.ResidueField O) (w354531 c (w357546 X)) (Sum.elim (fun _ => d) fun _ => c * (d - 1))
      ((IsLocalRing.residue O).comp (v657442 d G₀)) (Sum.forall.2 ⟨w354405 X, fun p => (k.gen N _ J (w357546 X)).2.2.1 d c (w354405 X) p.1 p.2⟩) fun K _ ψ x hx => by
        have hx' := (w249754 k (ψ.comp (IsLocalRing.residue O)) h₀ x).1 hx
        obtain ⟨ι, κ, n⟩ := hR K _ x hx'.1
        exact n (hx'.2 ι κ)
    obtain ⟨t, ht, n⟩ := w971503.v918387 ((IsLocalRing.residue O).comp (v657442 d G₀)) eT ⟨by rintro rfl; exact hu (map_zero _), e, he⟩ hu
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [w666946]
    exact (O.valuation_eq_one_iff (v657442 d G₀ t)).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 n)
  · obtain ⟨G₀, rfl, h₀⟩ : ∃ G₀ : J → v288669 N O, w910061 O.subtype G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d :=
      ⟨w357546 fun u => ⟨_, hO u.1 u.2.1⟩, w954424 _ _ hG fun _ => rfl, w354405 _⟩
    rw [w666946] at w573381
    refine ⟨G₀, rfl, fun K _ φ x hx => not_not.1 fun n => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    have h1 := ((w249754 k φ h₀ x).2 ⟨hx, fun ι κ => not_not.1 fun z => n ⟨ι, κ, z⟩⟩).2 _ (hm t i)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
    exact mul_ne_zero (((O.valuation_eq_one_iff (v657442 d G₀ t)).2 w573381).map φ).ne_zero (pow_ne_zero _ hi) h1
  choose q hq using fun (t : T) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm t i)
  choose C D hC h using fun p : (T × Fin N) × (J ⊕ (Fin c → J) × (Fin c → Fin N)) => bound (q p.1.1 p.1.2 p.2)
  have s0 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hC p
  refine ⟨∑ p, C p + 1, ∑ p, D p, by linarith, fun t G R hG hR hc x hx hx1 => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := not_not.1 fun n => hx1.not_lt ((pi_norm_lt_iff zero_lt_one).2 fun i => not_le.1 fun l => n ⟨i, l⟩)
  have key := congrArg (fun w => eval x (map (v657442 d G) w)) (hq t i)
  simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X, w460035 k hG] at key
  have : Nonempty ((Fin c → J) × (Fin c → Fin N)) := not_isEmpty_iff.1 fun E => by
    have : IsEmpty (J ⊕ (Fin c → J) × (Fin c → Fin N)) := ⟨fun j => j.elim (fun β => E.false (fun _ => β, fun _ => i)) E.false⟩
    have h0 := hq t i
    rw [Finset.univ_eq_empty, Finset.sum_empty, C_mul_X_pow_eq_monomial] at h0
    exact w713276 t (monomial_eq_zero.1 h0.symm)
  obtain ⟨π, hπ⟩ := Finite.exists_max fun π : (Fin c → J) × (Fin c → Fin N) => ‖eval x (v015178 G π.1 π.2)‖
  have hG' : ∀ j, ‖eval x (w354531 c G j)‖ ≤ ‖eval x (v015178 G π.1 π.2)‖ := Sum.forall.2 ⟨fun j => (norm_eq_zero.2 (hx.2 j)).trans_le (norm_nonneg _), hπ⟩
  refine ⟨π.1, π.2, (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := m t) hi)).trans ?_⟩
  rw [← norm_pow, ← norm_mul, ← key]
  refine (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le ((h ((t, i), j) _ R x hR (fun u => by simpa [v657442] using hc u.1 u.2.1) fun l =>
    ((norm_le_pi_norm x l).trans hx1.le).trans hR).trans (w971503.v505362.mono hR (hC _) le_rfl (Finset.single_le_sum (fun p _ => Nat.zero_le (D p)) (Finset.mem_univ _)))) (hG' j)).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  gcongr
  rw [Fintype.sum_prod_type]
  exact (Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun j _ => hC (p, j)) (Finset.mem_univ (t, i))).trans (le_add_of_nonneg_right zero_le_one)

end w675311.B.v739701
