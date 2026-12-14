import P.M16422
import P.M13538
import P.M08907
import P.M29836
import P.M43828
import P.M65044
import P.M10217
import P.M99389
import P.M67970

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w273414 {k : ℕ} (a : Fin k → ℤ) :
    (w643889 a).Monic ∧ (w643889 a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold w643889
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem w949723 {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (w127038 k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (w643889 a).map (algebraMap ℚ F) := by
  unfold w127038 w643889
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem w801997 {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : w806292 a u)
    (R : Type*) [CommRing R] : w038387 k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem w017371 {a b : ℕ} (h : a ≤ b) : w026530 a ≤ w026530 b := by
  unfold w026530
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w641232 {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ w558593 k = 1 := by
  obtain ⟨L, w262360, w788170, w225853⟩ := w821790 K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial w262360 (w788170.trans (w017371 hK))
  rw [w558593, hd, pow_mul, w225853 ζ hζ, one_pow]

theorem w674023 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : w733343 k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, w091271 (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      w091271 (w620534 k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, w091271 (w620534 k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = w321188 α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, w547617⟩ := w273414 a
  set f := w643889 a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have w045178 : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have w795580 : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have w749051 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨w749051⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← w547617, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have w428092 : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact w428092 ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have w986818 : g.Splits := IsSplittingField.splits M f
  have w192123 : g.natDegree = k := by rw [hg, natDegree_map, w547617]
  have w935519 : Multiset.card g.roots = k := by rw [← w986818.natDegree_eq_card_roots, w192123]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have w783857 : (w127038 k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    w949723 a M
  have w000881 : ∀ x : M, aeval x (w127038 k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← w783857]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have w432456 : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have w713276 : ∀ s, α s ≠ 0 := fun s h => by
    have := w432456 s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have w225469 : ∀ s, w091271 (H + 1) (α s) := fun s =>
    w616460 M k H _ (fun i => ha _) (α s) (by rw [w000881]; exact w432456 s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← w935519, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have w714569 : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, w826361, w513159, hPc, hPe⟩ := w414228 w634522 M k H _ α
    μ (fun i : Fin k => u i) hinj w713276 w225469 hμ (fun i => hu0 i i.2)
  have w773064 : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, w714569 s]
    · exact (natDegree_lt_iff_degree_lt h).2 (w513159 s)
  have h1 : w038387 k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := w801997 hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w354342 : ∀ m : ℕ, w321188 α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (w773064 s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : w038387 k (fun i => a (Fin.rev i)) (w321188 α P) := by
    intro m
    simp only [w354342, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := w580530 M k (fun i => a (Fin.rev i)) (α s) (μ s) (w713276 s)
      (by rw [w783857]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w264725 := w778628.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have w980622 : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have w411205 : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← w980622, eval_map, eval₂_hom, hx, map_zero]
  have w347148 : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have w428092 : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [w935519, w192123]), w980622]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [w428092]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have w740072 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (w411205 _ (w432456 s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, w347148]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, w795580, hστ, hinj, w713276, w225469, hμ,
    w714569, w740072, hD, w826361, w773064, hPc, fun m => congrFun w264725 m⟩


theorem w429972 {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : w091271 R x) : w091271 R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem w357297 {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (w321188 α P m) = w321188 (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold w321188
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def w064057 (k H : ℕ) : ℕ :=
  w620534 k H + (H + 1) ^ w558593 k + w014511 k H

theorem w611918 : w689213 w064057 := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, w795580, hστ, hinj, w713276, w225469, hμ, w714569, -, hD, w826361, w773064,
    hPc, hPe⟩ := w674023 hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, w795580, hστ, fun r hr => ?_⟩
  have hL : 0 < w558593 k := Nat.factorial_pos _
  have w882351 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => w714569 i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, w307765, -, w480332, hQb, hQe⟩ := w481071 K k H
    (w558593 k) (w620534 k H) n α P hnk hinj w713276 w225469
    (fun i => (w773064 i).trans_le (w882351 i)) hPc hL (fun ζ hζ => w641232 w795580 hζ) r hr
  have hB1 : (w620534 k H : ℝ) ≤ w064057 k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have w347809 : (((H + 1) ^ w558593 k : ℕ) : ℝ) ≤ w064057 k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have w789047 : (w103718 k H (w558593 k) (w620534 k H) : ℝ) ≤
      w064057 k H := by
    exact_mod_cast Nat.le_add_left _ _
  have w404064 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, w429972 hB1 w826361,
    fun i => w429972 w347809 (w480332 i),
    fun i j => w429972 w789047 (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero w404064))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (w307765 i))
  · have hσ := congrArg σ ((hPe (w558593 k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, w357297] at hσ
    unfold w321188 at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ w404064, one_mul]

theorem w252459 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem w440541 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem w397850 : Computable₂ w064057 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => w252459.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => w558593 p.1 :=
    (w969478 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => w620534 p.1 p.2 := by
    unfold w620534
    exact mul (w440541.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => w014511 p.1 p.2 := by
    unfold w014511 w103718
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem w744027 : w993394 :=
  ⟨w064057, w397850, w611918⟩

end w439130.v447140.v204334
