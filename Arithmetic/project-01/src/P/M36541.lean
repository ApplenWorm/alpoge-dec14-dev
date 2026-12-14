import P.M41489
import P.M65629
import P.M05746
import P.M02007

set_option autoImplicit false
namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P w858682.P.w207268
variable [v139598]
open MvPolynomial IntermediateField w955610 E291425 Matrix w740347 w456828 w439130.V.w618655
open Fintype (card)
attribute [local irreducible] w456828.w731930
noncomputable section
namespace w207268
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem w607294 {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : w272355 k g y a) (l : g ≤ g') : w272355 k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem w892050 {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : w272355 k g y a) : w272355 k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (w320133 i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem w296783 [CharZero L] {y : τ → L} {a : L} (h : w854558 g y a) : w272355 ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem w013063 (al : w655437) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : w821864 ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : w272355 ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := v132842 d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : w886607 M κ δ} (R : w805183 D k j G U) [Algebra R.Ω L]
theorem v424036 {x : τ → Fin (M + 1) → L} (h : v658437 R.I κ x) (i : τ) (n : ℕ) (H : w387038 M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.w281695 R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (w387038 M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : w387038 M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [w196953.N.w387345 p, w196953.N.w468006, z, map_zero, mul_zero]
  refine w658563 R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem w393737 {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.w676138 (R.β ∘ c))) ≤ w874281 O x ^ e := (w927671 (R.β ∘ c) x).symm ▸ w546770 O (fun _ => h _) x
omit [Algebra R.Ω L] in
def w002935 : w740347.S.w889322 ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.w281695, R.dim, fun i => C.w676138 (R.β ∘ R.f i),
  fun _ => w957142 _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => w393737 R O hO _ x) ?_
    rcases eq_or_ne (w874281 O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine w816080.w432499 O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.w676138 (R.β ∘ R.c i l) * C.w676138 (R.β ∘ R.f l)) = 0 := hx (R.w234448 i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (w393737 R O hO _ x) (w816080.w277953 O (v987712 (fun i => C.w676138 (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (w874281 O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, w874281 O ((v987712 (w002935 R).F)^[ν] (x i)) ^ w) = (w874281 · (v512875 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [w835973, show v987712 (w002935 R).F = fun (x : Fin (M + 1) → L) l => w001209 ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => w927671 _ x]
  rfl
omit [Algebra R.Ω L] in
def v528738 {r : ℕ} (P : Fin r → w387038 M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n w385141 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), w963519 ℚ w385141 y →
    v658437 R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 w385141 (η * (C.map (algebraMap R.Ω L) *ᵥ w401430 P x) J) (δ ^ ν) (w874281 · (v512875 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → w387038 M R.Ω}
theorem w683317 {N N' : w387038 M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : v528738 R P w m ν) : v528738 R Q w m ν := by
  obtain ⟨C, w849597, f⟩ := f
  refine ⟨C * w482155 m B, by rw [det_mul]; exact mul_ne_zero w849597 (w301422 d), fun L _ _ _ _ n₀ w385141 y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ w385141 y x c i u
  have w790841 : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => w645496.w713358 _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (v424036 R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (w790841 s N) (w790841 s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (v424036 R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := w525304 (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (w799124 w385141 · _ _) this).mpr (f J)
theorem v122109 (al : w655437) (w510753 : w672629) (l1 : M + δ ≤ k) (w079641 : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : v528738 R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → w387038 M R.Ω),
      v658437 R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, w849597, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.w715738 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (v072991 R.top R.w002935.1 (fun l => (w296783 (R.w002935.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, w223984⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have w501625 : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, w223984]
    cases ε a
    exacts [v _, u _]
  have w790841 : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose w385141 hD using fun a => w645496.w917704 t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n w385141 y x ⟨t1, hD⟩ i (w501625 (· ∈ adjoin R.Ω (Set.range x.uncurry)) (w790841 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have w624511 : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => w438756.P.v356603
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (w490915 (u 1 _ (by omega)) (u 1 _ (by omega)))
  have w570428 : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := w794073 w162210 w162210
  have w074350 : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := w245350 (w235580 w162210) (u 1 _ (by simp; omega))
  have w809400 : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := w490915 (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (v274435 (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (w490915 (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → w821864 ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (w433651 3 j).trans l
    refine ⟨t1.1, (w490915 n1 w570428).trans l, fun b => w892050 ε.symm ε.symm.injective w223984 ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := w296783 (R.w002935.2.2 b)
      obtain ⟨q, n', d', e'⟩ := w858682.w207268.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact w892050 (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact w607294 (w296783 (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : w821864 ℚ (T 8 (T 3 j)) y (v512875 R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (w490915 n1 ((Fintype.card_fin _).trans_le w074350)).trans (w433651 _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := w833574 (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := w013063 al (F _ le_rfl) (u 3 1 (by omega)) (d.trans w809400)
    rw [e] at this
    rw [Function.comp_apply, v512875, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := w510753 ℚ L n w385141 y ⟨t1, hD⟩ _ _ _ _ _ (F _ (w433651 _ _)) F' (Set.range_subset_iff.2
    (w501625 (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [w645496.w704364] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ w401430 P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => w645496.w713358 _ (w790841 s) (P (T s))))
  choose p dp f670928 using fun u => k _ (w692547 R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have w888237 : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (w938509 (k := 12) (w938509 (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => w575453 R.β (x1 0) ((dp u).trans w888237)
  obtain ⟨C', w464271, e⟩ := v482476 w849597 fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, w464271, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← f670928, mul_assoc, ← e]
  rfl
end w207268
open w207268

theorem w754048 (ne : w884680) (al : w655437) (w510753 : w672629) : w461908 := fun M κ δ k j G U D R l1 w079641 => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : v393366 R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, v528738 R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (w002935 R) R.t (fun i l => C.w676138 (R.β ∘ R.c i l)) fun i => ⟨R.w234448 i, fun _ => w957142 _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n w385141 y x c i u => ?_⟩⟩
    rw [← w207268.wt]
    exact h.2 L n w385141 y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, w849597, p⟩ := v122109 R al w510753 l1 w079641 (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, w996693, N, n, N', n', hN, hN', b⟩ := swap (v424036 R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 w849597
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (w361913 (hom a) (ind a))).trans (w224864 (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (w490915 le_rfl w438756.P.v356603)) w162210)
  have d : T 43 j + 1 ≤ T 50 j := w161764 (w490915 le_rfl w438756.P.v356603)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, w161764 (w490915 (w490915 (w161764 le_rfl) (c 0)) (w161764 (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    w996693, fun a m ν => let ⟨_, d, e⟩ := b a; w683317 R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := w996693 l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end w438756.P
