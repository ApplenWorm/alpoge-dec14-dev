import P.M05871

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.F
open MvPolynomial W W.w438850 A V K
open w703024 (w048350)
open w810138.F (w340002)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ w048350}
theorem w277309 : w048350 ≤ w340002.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem v714144 (h : w337609 ω f = 0) (m : v ∈ w859874 ω) : w337609 v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show w048350 →+* w340002 from Subring.inclusion w277309) f) = w337609 v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (w163892.1 m _ ((a ω).trans h))
theorem w979494 {R : Type} [CommRing R] (φ : MvPolynomial κ w048350 →+* R) (P : Polynomial (MvPolynomial (Fin e) w048350)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem w271110 (P : Polynomial (MvPolynomial (Fin e) w048350)) (o : κ) :
    w337609 v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (w337609 (v ∘ j)) (v o) := by
  rw [w979494, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev v930430 : MvPolynomial κ w048350 →+* MvPolynomial κ ℂ := map w048350.subtype
theorem w283190 : eval v (v930430 f) = w337609 v f := eval_map _ _ _
theorem w069986 (hi : AlgebraicIndependent w340002 (ω ∘ j)) (h : ∀ o, w811387 B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ w859874 ω, v ∘ j = x := v087072 hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map v930430, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => w283190)).trans
    ((w271110 P o).symm.trans (v714144 ((w271110 P o).trans b) m)))⟩

theorem w117227.mono (h : w117227 B Q f) (a : B ≤ B') (b : Q ≤ Q') : w117227 B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem w117227.mul (h : w117227 B Q f) (h' : w117227 B' Q' g) : w117227 (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem w117227.v227210 {s : Finset Λ} {f : Λ → MvPolynomial κ w048350} (h : ∀ i, w117227 B Q (f i)) : w117227 (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using w117227.mul (h a) ih
instance : Algebra.IsIntegral ℤ w048350 := ⟨fun x => (isIntegral_algHom_iff w048350.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem w525928 (h : ∀ o, w811387 B Q (ω o) (ω ∘ j)) (w858269 : 0 ≤ B) (m : v ∈ w859874 ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : w117227 B' Q' f) : w134706 (B' + Q' * (B + Q * G + 1)) (w337609 v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → w048350), w337609 (fun i => (u i : ℂ)) = w048350.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg w048350.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (w337609 u) = w410163 σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 w042049 using h
  replace p2 := fun o => (w271110 (P o) o).symm.trans (v714144 ((w271110 (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ w048350 := fun o => isIntegral_trans (A := w048350) _ ⟨_, (p1 o).map (eval fun i => (n i : w048350)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (w042049 o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev w579066 : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev v514491 (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def v858588 (k : ℕ) (f : MvPolynomial κ w048350) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp w048350.subtype) (X ∘ some) f
theorem w947461 (k : ℕ) (f : MvPolynomial κ w048350) : IsWeightedHomogeneous w579066 (v858588 k f) k := by
  have : IsWeightedHomogeneous w579066 (eval₂Hom (C.comp w048350.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ w579066 (some o))
  simpa [v858588] using ((isWeightedHomogeneous_X ℂ w579066 none).pow k).mul this
theorem w236433 (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ w048350) :
    χ (v858588 k f) = χ (X none) ^ k * w337609 (fun o => χ (X (some o))) f := by
  rw [v858588, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem w577794 (k : ℕ) (f : MvPolynomial κ w048350) : eval (v514491 v) (v858588 k f) = w337609 v f := by simpa using w236433 (aeval (v514491 v)) k f
theorem w492887 {k : ℕ} : w284578 (w859874 ω) w579066 v514491 (v858588 k f) = 0 ↔ w337609 ω f = 0 := by
  simp only [w400578 (w947461 k f), w577794]
  exact ⟨fun h => h _ (w772659 ω), fun h _ => v714144 h⟩
theorem w587055 [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (w384715 M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem w730310 (h : f.totalDegree ≤ Q) : (v930430 f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := w284578 (w859874 ω) w579066 v514491
theorem v609327 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (v858588 k f) = 0 ↔ w337609 ω f = 0)
    (hd : ∀ o, w811387 B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ w048350} (w277002 : w337609 ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', w337609 ω (b l') ≠ 0 ∧ w337609 ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : w438850.w056596 T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (v858588 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ w048350 →+* 𝔄, (∀ k f, φ (v858588 k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp w048350.subtype) (X ∘ some)),
    fun k f => by rw [v858588, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (v858588 1 (b l₂)) - φ (v858588 1 (b l₁))) * ψ (X (j i)) = φ (v858588 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp w048350.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((w271110 P o).trans p2)
    rw [l, pow_zero, one_mul, w979494, show ψ.comp C = (algebraMap ℂ _).comp w048350.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 w277002))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def w486039 (a p h : MvPolynomial κ w048350) (b : Option Λ → MvPolynomial κ w048350) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ w859874 ω,
  w337609 v (b none) ≠ 0 → w337609 v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖w337609 v (b l) / w337609 v (b none)‖ ≤ ρ) →
    ‖w337609 v a / w337609 v (b none) ^ k‖ ^ N * ‖w337609 v p‖ ≤ K * ρ ^ (k * N + k') * ‖w337609 v h‖
variable {a p h : MvPolynomial κ w048350} {b : Option Λ → MvPolynomial κ w048350} {Δ k k' : ℕ}
theorem w609506 (H : w486039 ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : w682062 (w859874 ω) w579066 v514491 →ₐ[ℂ] ℂ,
    χ (Φ ω (v858588 (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (v858588 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (v858588 k a))‖ ^ N * ‖χ (Φ ω (v858588 (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (v858588 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (v858588 k f)) = _ := w236433 (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ w859874 ω := fun P q => by
    have := congrArg χ ((w392670 (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using w684590.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖w337609 v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖w337609 v a‖ / ‖w337609 v (b none)‖ ^ k) ^ N * ‖w337609 v p‖ * (‖u‖ * ‖w337609 v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖w337609 v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖w337609 v (b none)‖)) ^ (k * N + k') * ‖w337609 v h‖ * (‖u‖ * ‖w337609 v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem w237652 (h : ∀ x, ∃ v ∈ w859874 ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (v858588 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (w390991 fun _ => w947461 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases w253539 : y 0 = 0
    · simp [w253539]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, w553927 q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [w577794]) fun i => by
      simp [w577794, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ w253539])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem w033074 [Fintype Λ] (hi : AlgebraicIndependent w340002 (ω ∘ j)) (hd : ∀ o, w811387 B Q (ω o) (ω ∘ j))
    (dg : w943908 (w859874 ω) 1 (fun v i => w337609 v (b i)) e Δ) (w277002 : w337609 ω (b none) ≠ 0) (p0 : w337609 ω p ≠ 0)
    (hx : ∀ i, ∃ l l', w337609 ω (b l') ≠ 0 ∧ w337609 ω ((b l' - b l) * X (j i) - b l') = 0) (H : w486039 ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      v658437 (w859874 ω) (fun v => w384715 M fun i => w337609 v (b i)) ∧ Int (w859874 ω) Set.univ k (w337609 · a) fun v => w384715 M fun i => w337609 v (b i) := by
  have : IsDomain (w682062 (w859874 ω) w579066 v514491) := w515554 (by
    rw [show v514491 = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact w403806 ω w579066 _) ⟨_, w772659 ω⟩
  have : Algebra.FiniteType ℂ (w682062 (w859874 ω) w579066 v514491) := .of_surjective _ w549769
  obtain ⟨M, m1, w066881⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (v858588 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, w207706⟩ := v655071 dg 1 (fun o => o.elim (X i) (w384715 M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, w499282 _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← w577794 1] at w207706
    replace w207706 := w297871.2 ((w429538 _ w579066 v514491 (fun i => w947461 1 (b i)) _).trans w207706)
    simpa only [AlgHom.comp_apply, aeval_X, w880139] using w353225 ((Φ ω).comp (aeval fun i => v858588 1 (b i))) w207706) Finset.univ
  have s := w499282 w579066 M _ fun i => w947461 1 (b i)
  obtain ⟨a1, G, a2, a3, w560602⟩ := w152218 _ _ (w237652 (w069986 hi hd)) _ (fun T c t i => w066881 T c t i (Finset.mem_univ i)) 
    (fun T c t r => gen T (v609327 w492887 hd w277002 hx T c t r)) _ _ _
    (mt w492887.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ w277002) (mul_ne_zero w277002 p0))) (w609506 H)
  refine ⟨M, m1, ?_, (w506658 a2 rfl a3).int fun v m => ?_⟩
  · have := (w390991 s).1 ((funext (w880139 (Φ ω) M fun i => v858588 1 (b i))).symm ▸ a1)
    simp only [w880139, w577794] at this
    exact this
  have : v439092 (w859874 ω) w579066 v514491 (aeval (fun o : Option _ => o.elim (v858588 k a) (w384715 M fun i => v858588 1 (b i))) G) = 0 := w297871.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, w880139 _ _ _ _])).trans w560602))
  rw [w429538 (w' := w788783 k) _ _ _ fun o => by cases o; exacts [w947461 k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((w287206 _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, w880139, w577794]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def v231836 : R := Y ^ r * (Y * r * Y + 1) ^ e
def w747348 : R := Y * (2 * ((e + 1) * (v231836 e r Y * (e + 1) ^ e * 1) + 1))
def w779923 : R := (e + 1) * (v231836 e r Y * (e + 1) ^ e * (v231836 e r Y + Y + 2) ^ c)
def w236842 : R := (v231836 e r Y + Y + (e + 1) + (w747348 e r Y + (Y + Y * (Y + Y * w779923 e r c Y + 1))) + 2) ^ c + Y * w747348 e r Y
end
theorem v537254 (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ w048350) (b : Option Λ → MvPolynomial κ w048350), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent w340002 (ω ∘ j) → (∀ o, w816339 Y (ω ∘ j) (ω o)) → (∀ o, w811387 Y Y (ω o) (ω ∘ j)) → w117227 Y Y a → (∀ o, w117227 Y Y (b o)) →
    w337609 ω (b none) ≠ 0 → w337609 ω p ≠ 0 → (∀ i, ∃ l l', w337609 ω (b l') ≠ 0 ∧ w337609 ω ((b l' - b l) * X (j i) - b l') = 0) → w486039 ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ w134706 (w236842 e (Fintype.card κ) c Y : ℕ) d ∧ Le (w236842 e (Fintype.card κ) c Y : ℕ) k (d * w337609 ω a) fun o => w337609 ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l w450000 kY hi hr hd w537118 w582664 w277002 p0 hx H => ?_
  obtain ⟨M, m1, w066881, w894543⟩ := w033074 (Δ := v231836 e (Fintype.card κ) Y) hi hd (by
    simpa only [w283190, v231836, Nat.cast_id] using v201174 _ ω hr (wt := 1) (p := fun o => v930430 (b o)) fun o => w730310 ((w582664 o).1.trans (mul_one Y).ge)) w277002 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (w747348 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [w747348]
    simp only [Nat.cast_id]
    generalize (e + 1) * (v231836 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (v930430 a) (w384715 M fun i => v930430 (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (w337609 v a) (w384715 M fun i => w337609 v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, w880139, w283190]
  have w627172 : ∀ o, (q o).totalDegree ≤ Y * w788783 k o := fun o => by
    cases o
    exacts [w730310 (w537118.1.trans (Nat.le_mul_of_pos_right Y w450000)), w587055 M (fun i => w730310 ((w582664 i).1.trans (mul_one Y).ge)) _]
  have w674330 := w403806 ω (w788783 k) q
  have w399631 := v201174 _ ω hr w627172
  rw [hq] at w674330 w399631
  obtain ⟨d, d0, d1, w485701⟩ := rel _ _ (w859874 ω) (w337609 · a) (fun v => w384715 M fun i => w337609 v (b i)) k (v231836 e (Fintype.card κ) Y)
    ((w747348 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (w779923 e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨w674330, w399631, {v ∈ w859874 ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ w779923 e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, w570428⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [w249835.mono (w525928 hd Y.cast_nonneg m n1 w570428 w537118) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          w249835.v957874 _ _ _ (fun i _ => w525928 hd Y.cast_nonneg m n1 w570428 (w582664 i)) (hM _)]⟩, fun J w446294 P hP z => by
        simp only [← congrFun hq, ← w750584] at z ⊢
        exact w345994 (w069986 hi hd) (w450000.trans_le kY) hr (w250676 w627172 hP) fun v m n n1 w570428 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (w446294.trans (by gcongr)))), w570428⟩⟩ ⟨id, w066881⟩ w894543
  obtain ⟨d2, d3⟩ := w954638 w485701 (w772659 ω)
  clear w485701 rel w399631 m1
  rw [w236842]
  generalize w747348 e (Fintype.card κ) Y = w971503 at *
  generalize w779923 e (Fintype.card κ) c Y = G at *
  generalize v231836 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, w249835.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [w384715, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ w384715 M fun i => w337609 ω (b i)‖ ≤ Real.exp w971503 * ‖φ ∘ fun i => w337609 ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, w880139]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => w337609 ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp w971503.cast_nonneg
theorem v105279 [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, w134706 B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => w249835.v227210 (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem w348245 : w964849 := fun e n => by
  classical
  obtain ⟨c, core⟩ := v537254 e
  obtain ⟨c', hc⟩ := w405995 (fun r => show v921748 fun x => x * w236842 e r c (x * (x * x + x * x)) by
    simp only [w236842, w779923, w747348, v231836]
    with_reducible_and_instances repeat' first | exact v921748.v011996 | exact v921748.const _ | apply v921748.add | apply v921748.mul | apply v921748.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln w082622 w634411 _ w858269 hi hr w537118 sa' a0 p0 w582664 hx H => ?_⟩
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le w858269, Q.cast_nonneg (α := ℝ)]⟩
  have w369714 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ w048350 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ w048350) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ w048350 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => w337609 v (b l) / w337609 v (b' l)
  have w392112 : ∀ f o, w117227 B Q f → w117227 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => w117227.mono (w117227.v227210 (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (w582664 _).2.1]) (by push_cast; gcongr; exact w369714) (by gcongr; exacts [w369714, by omega])
  have w384013 : ∀ o, w117227 B Q (ν o) := fun o => by cases o; exacts [sa', (w582664 _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have w038366 : ∀ v f o, w337609 v (m o) ≠ 0 → w337609 v (E f o) = w337609 v (E a' none) * (w337609 v f / w337609 v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, w337609 v (E a' none * E a' none) ≠ 0 ↔ ∀ o, w337609 v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have w779527 : ∀ v, (∀ o, w337609 v (m o) ≠ 0) → ∀ o, w337609 v (E (ν o) o * E a' none) = w337609 v (E a' none * E a' none) * β v o ∧
      w337609 v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = w337609 v (E a' none * E a' none) ^ (k + 1) * (w337609 v a / w337609 v a' * β v o) :=
    fun v q o => by
      have : w337609 v (ν o) / w337609 v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, w038366 v (ν o) o (q o), w038366 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, w337609 ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (w582664 _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have w702372 : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (w369714.trans w702372) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, w080042, w773159⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(w080042 m).1.trans (by omega), (w080042 m).2⟩, w773159⟩)
    (fun o => let ⟨P, p1, p2, w042049⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (w042049 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 w702372), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (w117227.mono (w117227.mul (w117227.mul (w392112 _ _ w537118) (w392112 _ _ (w384013 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using w117227.v227210 (s := .range k) fun _ => w117227.mul (w392112 _ none sa') (w392112 _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => w117227.mono (w117227.mul (w392112 _ _ (w384013 o)) (w392112 _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', w087246, w105579⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (w779527 ω mω _).1, (w779527 ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero w087246 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ w105579⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : w337609 v (E a' none * E a' none) ≠ 0 := q
      have w087246 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (w779527 v w087246 l).1 ▸ r l
      have := H v mv (w087246 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨w087246 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(w779527 v w087246 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(w779527 ω mω _).1, (w779527 ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (w236842 e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w369714) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [w236842, w779923, w747348, v231836])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, w249835.mono (w249835.v227210 _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (v105279 ((nz ω).2 mω) rfl d1 d2) this⟩

end w581521.w632733.H.F
