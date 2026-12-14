import P.M17326
import P.M35633

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w901613.w983438
open MvPolynomial NumberField Filter IntermediateField w955610 E291425
open w439130.V.w618655 (v992012)

theorem w942931 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, ∀ g', g ≤ g' → v992012 g' P :=
  (eventually_ge_atTop (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs)).mono fun _ h _ h' =>
    ⟨((Nat.le_add_right _ _).trans h).trans h', (((Nat.le_add_left _ _).trans h).trans h').trans Nat.lt_two_pow_self.le⟩

theorem w497800 {σ : Type} [Fintype σ] (e : ℕ) : {H : MvPolynomial σ ℤ | H ≠ 0 ∧ v992012 e H}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ)) (fun H h μ _ => ?_) (fun H h H' h' q => ?_)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2.2
      · simp [notMem_support_iff.1 hs]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · have a := congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      simpa using a
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.2.1, z H' h'.2.1]

theorem w475303 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module w439130 w439130.V w439130.V.w618655 w439130.w906888 w439130.w906888.w487073

theorem w200403 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * v088870 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * w836812 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [v088870, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

end

variable {Ω : Type} [Field Ω]

theorem w831264 {τ : Type} [CharZero Ω] (ξ : τ → Ω) (P : MvPolynomial τ ℤ) (h0 : P ≠ 0) (h : aeval ξ P = 0) :
    ∃ Q : MvPolynomial τ ℤ, aeval ξ Q = 0 ∧ ∃ l, aeval ξ (pderiv l Q) ≠ 0 := by
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_contra hc
    have h1 : ∀ l, pderiv l P = 0 := fun l => by
      by_contra h2
      obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h2) fun s : τ →₀ ℕ => s.sum fun _ e => e
      have h3 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv P m ▸ mem_support_iff.1 hm)))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← e, hn] at h3
      exact hc (ih _ h3 _ h2 (by_contra fun h4 => hc ⟨P, h, l, h4⟩) rfl)
    have h2 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ P).2 fun m hm l => by
      by_contra h3
      have h4 := coeff_pderiv (i := l) P (m - Finsupp.single l 1)
      rw [h1, Finsupp.sub_add_single_one_cancel h3] at h4
      exact mul_ne_zero (mem_support_iff.1 hm) (by positivity) h4.symm)
    rw [h2, algHom_C, eq_intCast, Int.cast_eq_zero] at h
    exact h0 (by rw [h2, h, map_zero])

theorem v113546 {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := w475303 ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

theorem v013988 {F : Type} [Field F] (z : w439130.V.v294081 Ω F) (a : z.A) : z.val a = z.φ a := dif_pos a.2

theorem v791575 {F : Type} [Field F] (z : w439130.V.v294081 Ω F) (a : z.A) (h0 : (a : Ω) ≠ 0) (h : (a : Ω)⁻¹ ∈ z.A) :
    z.φ a * z.φ ⟨_, h⟩ = 1 := by
  rw [← map_mul, ← z.φ.map_one]
  exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0))

theorem w124476 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) (ξ : τ → A) (P : MvPolynomial τ ℤ) :
    f (aeval ξ P) = aeval (fun l => f (ξ l)) P := DFunLike.congr_fun (comp_aeval ξ f.toIntAlgHom) P

theorem w945694 {E : ℕ → ℕ} (h : w439130.v819083.w842224 E) : w262917 := by
  intro Ω B _ _ _ n D y u hy hu alg ε hε
  classical
  have := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
  obtain ⟨K, hK⟩ : ∃ K, K = Subfield.closure (Set.range (w972091 y u)) := ⟨_, rfl⟩
  have hx : ∀ o, w972091 y u o ∈ K := fun o => hK ▸ Subfield.subset_closure ⟨o, rfl⟩
  have st : ∀ a, ∀ g ∈ K, D a g ∈ K := fun a g hg => by
    obtain ⟨l, hl⟩ := Submodule.mem_one.1 (w088531 ((D a).restrictScalars ℚ) (Set.range y)
      (K.toIntermediateField fun q => by simp) (Set.range_subset_iff.2 fun b => hx (some (.inl b))) 1
      (Set.forall_mem_range.2 fun b => Submodule.mem_one.2 ⟨if a = b then 1 else 0, by
        refine .trans ?_ (hy a b).symm; split_ifs <;> rfl⟩) hg
      (w434203 _ y u alg (fun b => ⟨⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩, rfl⟩) (hK.le hg)))
    exact (show (l : Ω) = D a g from hl) ▸ l.2
  rw [← hK]
  have ind : AlgebraicIndependent ℤ y := algebraicIndependent_iff.2 fun P hP => by
    by_contra h0
    obtain ⟨Q, w087246, l, w105579⟩ := w831264 y P h0 hP
    have := v113546 (D l) y Q
    rw [w087246, map_zero] at this
    exact w105579 (by simpa [hy] using this.symm)
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  haveI : Algebra.IsAlgebraic ℤ w687479 := Algebra.IsAlgebraic.trans ℤ ℚ w687479
  have ex : ∀ k : B × Fin n, ∃ Q : MvPolynomial (Option (Fin n)) ℤ, aeval (fun o => o.elim (u k.1 k.2) y) Q = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (u k.1 k.2) y) (pderiv none Q) ≠ 0 := fun k => by
    have h1 : ¬AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim (u k.1 k.2) y := fun h =>
      transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1 (h.extendScalars w687479)).2 (alg k.1 k.2)
    rw [algebraicIndependent_iff] at h1
    push Not at h1
    obtain ⟨P, p1, p0⟩ := h1
    obtain ⟨Q, w087246, l, w105579⟩ := w831264 _ P p0 p1
    refine ⟨Q, w087246, fun w358612 => ?_⟩
    rcases l with _ | l
    · exact w105579 w358612
    have := v113546 (D l) (fun o : Option (Fin n) => o.elim (u k.1 k.2) y) Q
    rw [w087246, map_zero, Fintype.sum_option, w358612] at this
    exact w105579 (by simpa [hy] using this.symm)
  choose Q w087246 w105579 using ex
  let ξ : Fin n ⊕ B × Fin n → Ω := fun l => w972091 y u (some l)
  let ι : B × Fin n → Option (Fin n) → Fin n ⊕ B × Fin n := fun k o => o.elim (.inr k) .inl
  have hι : ∀ k, Function.Injective (ι k) := by
    rintro k (_ | a) (_ | b) e
    exacts [rfl, absurd e Sum.inr_ne_inl, absurd e Sum.inl_ne_inr, congrArg some (Sum.inl_injective e)]
  have eι : ∀ k, ξ ∘ ι k = fun o => o.elim (u k.1 k.2) y := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, r1, r2, w080042⟩ : ∃ ρ : B × Fin n → MvPolynomial (Fin n ⊕ B × Fin n) ℤ, (∀ k, aeval ξ (ρ k) = 0) ∧
      (∀ k, aeval ξ (pderiv (.inr k) (ρ k)) ≠ 0) ∧ ∀ k j, k ≠ j → pderiv (.inr j) (ρ k) = 0 := by
    refine ⟨fun k => rename (ι k) (Q k), fun k => by rw [aeval_rename, eι, w087246], fun k => ?_, fun k j e =>
      pderiv_eq_zero_of_notMem_vars fun m => ?_⟩
    · rw [show pderiv (.inr k) (rename (ι k) (Q k)) = _ from pderiv_rename (hι k) none _, aeval_rename, eι]
      exact w105579 k
    · obtain ⟨_ | o, -, e'⟩ := mem_vars_rename _ _ m
      exacts [e (Sum.inr_injective e'), Sum.inl_ne_inr e']
  have w752815 : ∀ {τ : Type} (w : τ → Ω) (P : MvPolynomial τ ℤ), (∀ l, w l ∈ K) → aeval w P ∈ K := fun w P hw =>
    w124476 K.subtype (fun l => ⟨w l, hw l⟩) P ▸ Subtype.prop _
  have w148712 : ∀ β, w527511 D (u β) ∈ K := fun β => by
    rw [w527511, Matrix.det_apply']
    exact sum_mem fun s _ => mul_mem (intCast_mem K _) (prod_mem fun i _ =>
      div_mem (st _ _ (hx (some (.inr (β, i))))) (hx (some (.inr (β, i)))))
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin n ⊕ B × Fin n) := ⟨_, rfl⟩
  obtain ⟨g, ⟨g1, g2⟩, w969539, w120277, w393090⟩ := (((eventually_all.2 fun i => w942931 (ρ i)).and
    (eventually_all.2 fun l : Fin n ⊕ B × Fin n => w942931 (X l))).and ((w942931 (σ := Fin n ⊕ B × Fin n) 1).and
    ((eventually_ge_atTop (Fintype.card (Fin n ⊕ B × Fin n) + Fintype.card (B × Fin n))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds
      (show 0 < ε / (N + 1) by positivity)))))).exists
  obtain ⟨G, hG, m1, w066881, w894543, w258653, w743280, w399601⟩ : ∃ G : Finset Ω, (∀ t ∈ G, t ∈ K) ∧ (∀ l, ξ l ∈ G) ∧ (∀ s l, D s (ξ l) ∈ G) ∧
      (∀ l, (ξ l)⁻¹ ∈ G) ∧ (∀ k, (aeval ξ (pderiv (.inr k) (ρ k)))⁻¹ ∈ G) ∧ (∀ β, (w527511 D (u β))⁻¹ ∈ G) ∧
      ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → v992012 (E g) H → (aeval y H)⁻¹ ∈ G := by
    have fin := (Set.finite_range ξ).union ((Set.finite_range fun p : Fin n × _ => D p.1 (ξ p.2)).union
      ((Set.finite_range fun l => (ξ l)⁻¹).union ((Set.finite_range fun k => (aeval ξ (pderiv (.inr k) (ρ k)))⁻¹).union
      ((Set.finite_range fun β => (w527511 D (u β))⁻¹).union
      ((w497800 (σ := Fin n) (E g)).image fun H => (aeval y H)⁻¹)))))
    refine ⟨fin.toFinset, fun t ht => ?_, ?_⟩
    · rcases fin.mem_toFinset.1 ht with ⟨l, rfl⟩ | ⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨k, rfl⟩ | ⟨β, rfl⟩ | ⟨H, -, rfl⟩
      exacts [hx _, st _ _ (hx _), inv_mem (hx _), inv_mem (w752815 _ _ fun l => hx _), inv_mem (w148712 β),
        inv_mem (w752815 _ _ fun b => hx (some (.inl b)))]
    · simp only [fin.mem_toFinset]
      exact ⟨fun l => .inl ⟨l, rfl⟩, fun s l => .inr (.inl ⟨(s, l), rfl⟩), fun l => .inr (.inr (.inl ⟨l, rfl⟩)),
        fun k => .inr (.inr (.inr (.inl ⟨k, rfl⟩))), fun β => .inr (.inr (.inr (.inr (.inl ⟨β, rfl⟩)))),
        fun H a b => .inr (.inr (.inr (.inr (.inr ⟨H, ⟨a, b⟩, rfl⟩))))⟩
  refine ⟨w148712, G, hG, E g, fun F _ _ z hz a b => ?_⟩
  let w005195 : Fin n ⊕ B × Fin n → z.A := fun l => ⟨ξ l, hz _ (m1 l)⟩
  let V : Fin n → Fin n ⊕ B × Fin n → z.A := fun s l => ⟨D s (ξ l), hz _ (w066881 s l)⟩
  have c1 : ∀ P : MvPolynomial (Fin n ⊕ B × Fin n) ℤ, ((aeval w005195 P : z.A) : Ω) = aeval ξ P :=
    w124476 z.A.subtype w005195
  have u1 : ∀ l, z.φ ⟨_, hz _ (w894543 l)⟩ = (z.φ (w005195 l))⁻¹ := fun l =>
    eq_inv_of_mul_eq_one_right (v791575 z (w005195 l) (w768137 hy hu (some l)) _)
  have w513829 : ∀ β, z.val (w527511 D (u β)) = (Matrix.of fun s t => z.φ (V s (.inr (β, t))) / z.φ (w005195 (.inr (β, t)))).det ∧
      z.val (w527511 D (u β)) ≠ 0 := fun β => by
    have e : w527511 D (u β) = ((Matrix.of fun s t => V s (.inr (β, t)) * ⟨_, hz _ (w894543 (.inr (β, t)))⟩).det : z.A) := by
      show _ = z.A.subtype _
      rw [RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun s t => div_eq_mul_inv (D s (u β t)) (u β t))
    refine ⟨?_, ?_⟩
    · rw [e, v013988, z.φ.map_det]
      exact congrArg Matrix.det (Matrix.ext fun s t => (z.φ.map_mul _ _).trans (by rw [u1, ← div_eq_mul_inv]; rfl))
    · have w456038 := hu β
      have w475049 := hz _ (w743280 β)
      rw [e] at w456038 w475049 ⊢
      rw [v013988]
      exact left_ne_zero_of_mul_eq_one (v791575 z _ w456038 w475049)
  rcases h g (Fin n) (B × Fin n) (B × Fin n) ρ (fun k => X (.inr k)) (fun _ => 1) w120277
    (fun i => g1 i _ (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) (fun k => ⟨g2 _ g le_rfl, w969539 g le_rfl⟩) F
    (fun l => z.φ (w005195 l)) (fun s l => z.φ (V s l)) (fun k => z.φ (w005195 (.inr k))) (fun s k => z.φ (V s (.inr k)))
    ⟨fun k => by rw [← w124476, show aeval w005195 (ρ k) = 0 from Subtype.ext ((c1 _).trans (r1 k)), map_zero],
      by
        rw [show (Matrix.of fun i j => aeval (fun l => z.φ (w005195 l)) (pderiv (.inr j) (ρ i))) =
          Matrix.diagonal fun k => z.φ (aeval w005195 (pderiv (.inr k) (ρ k))) from Matrix.ext fun i j => by
            rw [Matrix.of_apply, Matrix.diagonal_apply]
            split_ifs with e
            · rw [← e, w124476]
            · rw [w080042 i j e, map_zero], Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun k _ => left_ne_zero_of_mul_eq_one
          (v791575 z _ (by rw [c1]; exact r2 k) (by rw [c1]; exact hz _ (w258653 k))),
      fun s t => by
        beta_reduce
        rw [show V s (.inl t) = if s = t then 1 else 0 from Subtype.ext ((hy s t).trans (by split_ifs <;> rfl))]
        split_ifs
        exacts [map_one _, map_zero _],
      fun s k => by
        simp only [← w124476, ← map_mul, ← map_sum]
        rw [← z.φ.map_zero]
        refine congrArg _ (Subtype.ext ?_)
        have := v113546 (D s) ξ (ρ k)
        rw [r1, map_zero] at this
        refine Eq.trans ?_ this.symm
        rw [AddSubmonoidClass.coe_finset_sum]
        exact Finset.sum_congr rfl fun l _ => congrArg (D s (ξ l) * ·) (c1 _)⟩
    (fun k => by simp) (fun s k => by
      simpa [-pderiv_X] using (w475303 (fun l => z.φ (w005195 l)) (fun l => z.φ (V s l)) (.inr k) 1).symm)
    with ⟨H, h0, h1, h2⟩ | key
  · have e : ((aeval (fun l => w005195 (.inl l)) H : z.A) : Ω) = aeval y H := w124476 z.A.subtype _ H
    exact (left_ne_zero_of_mul_eq_one (v791575 z _ (by rw [e]; exact fun c => h0 (ind.eq_zero_of_aeval_eq_zero H c))
      (by rw [e]; exact hz _ (w399601 H h0 h1))) ((w124476 z.φ _ H).trans h2)).elim
  have k := key (fun w s => (a w, s)) (fun w s => (b w, s)) (fun w c => (w513829 _).2 ((w513829 _).1.trans c))
    fun w c => (w513829 _).2 ((w513829 _).1.trans c)
  have e2 : ∀ l, z.val (w972091 y u (some l)) = z.φ (w005195 l) := fun l => v013988 z (w005195 l)
  rw [_root_.funext fun β => (w513829 β).1, show (fun β i => z.val (u β i)) = fun β i => z.φ (w005195 (.inr (β, i))) from
    _root_.funext fun β => _root_.funext fun i => e2 (.inr (β, i))]
  refine le_trans k (add_le_add ?_ ((w200403 _ F).trans_eq (by rw [Nat.cast_mul, Nat.cast_pow])))
  have h0 := Height.logHeight_nonneg fun o => z.val (w972091 y u o)
  have h1 := Finset.sum_le_card_nsmul Finset.univ (fun l => Height.logHeight₁ (z.φ (w005195 l))) _ fun l _ => by
    refine le_trans (le_of_eq ?_) (Height.logHeight_comp_le ![some l, none] fun o => z.val (w972091 y u o))
    rw [Height.logHeight₁_eq_logHeight]
    congr 1
    funext i
    fin_cases i
    exacts [(e2 l).symm, ((v013988 z 1).trans z.φ.map_one).symm]
  rw [nsmul_eq_mul, Finset.card_univ, ← hN] at h1
  refine (mul_le_mul w393090 h1 (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem w041904 : w262917 :=
  w945694 (w439130.v819083.w947448 w439130.w906888.w487073.w638647 _ w439130.v819083.w293031)

end w901613.w983438
