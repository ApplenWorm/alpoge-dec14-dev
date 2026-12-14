import P.M71544
import P.M95820
import P.M70619

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.P
open Matrix Complex MvPolynomial w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H
open w581521.w234091 (v778588 SL w563233 w023450 w917721 w125699 w608540 w587449 w825642)
open w581521.w234091.w801962 (w636601 w047497 w201548)
open w581521.v783488 (w122178)
open w810138.F (w340002 v343061)
open scoped IntermediateField

theorem w556295 {x : ℂ} : x ∈ w340002 ↔ w123946 x := mem_algebraicClosure_iff
theorem w657967 : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun _ => w556295.1).to_subtype
theorem w608306 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem w119897 {x : ℂ} (h : IsAlgebraic w340002 x) : w123946 x := w608306 h
theorem w057925 {ζ a : ℂ} (h : a ∈ ℚ⟮ζ⟯) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ a = a :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h
theorem v418731 {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, w123946 a) : ∃ ζ, IsIntegral ℤ ζ ∧ ∀ a ∈ S, a ∈ ℚ⟮ζ⟯ := by
  haveI := f.to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ S)
  obtain ⟨N, w314287, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))).exists_integral_multiple
  refine ⟨N • (t : ℂ), hN, fun a m => (?_ : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin _ _ m)⟩
  refine (IntermediateField.lift_top ℚ _).ge.trans ?_
  rw [← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  have := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (N • (t : ℂ))) (intCast_mem _ N)
  rwa [show N • (t : ℂ) / N = t from by rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 w314287)]] at this
theorem w989967 (a2 : w810138.F.w410957) {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, w123946 a → σ a = a) → ‖σ z‖ ≤ B) : w123946 z := by
  by_contra t
  obtain ⟨n, hn⟩ := exists_nat_gt (B + ‖z‖)
  obtain ⟨σ, a, b⟩ := (a2 w340002 w657967).1 1 ![z] ![n - z] (algebraicIndependent_iff_transcendental.2 fun q => t (w119897 q))
    (algebraicIndependent_iff_transcendental.2 fun q => t (by simpa using (isAlgebraic_nat n).sub (w119897 q)))
  have := h σ fun x m => a x (w556295.2 m)
  have e := norm_sub_norm_le (n : ℂ) z
  rw [show σ z = n - z from b 0] at this
  rw [Complex.norm_natCast] at e
  linarith

theorem v791575 (a2 : w810138.F.w410957) {P : Type} (T : Subalgebra ℂ (P → ℂ)) (nz : ∀ f ∈ T, ∀ g ∈ T, f * g = 0 → f = 0 ∨ g = 0)
    (ρ : (ℂ ≃+* ℂ) → P → P → Prop) (w020667 : ∀ σ, (∀ a, w123946 a → σ a = a) → ∀ x', ∃ x, ρ σ x x') {R R' : P → ℂ} {𝓔 : Set (P → ℂ)}
    (hE : ∀ f ∈ 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x)) (m : R ∈ Algebra.adjoin ℂ 𝓔) (m' : R' ∈ Algebra.adjoin ℂ 𝓔)
    (e : R * R' ∈ Submonoid.closure 𝓔) (ne : R * R' ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧ (∀ a ∈ S, w123946 a) ∧
      ∀ σ, (∀ a ∈ S, σ a = a) → ∀ x x', ρ σ x x' → z * R x' = σ (z * R x) := by
  classical
  have cl : ∀ f ∈ Submonoid.closure 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x) := fun f h =>
    Submonoid.closure_induction hE ⟨one_mem _, fun σ _ _ _ => (map_one σ).symm⟩ (fun f g _ _ a b => ⟨mul_mem a.1 b.1,
      fun σ x x' r => by rw [Pi.mul_apply, Pi.mul_apply, a.2 σ x x' r, b.2 σ x x' r, map_mul]⟩) h
  obtain ⟨t, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m)
  obtain ⟨t', w368369, w740169⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m')
  obtain ⟨κ, i, hi, sp, li⟩ := exists_linearIndependent' ℂ (Subtype.val : ↥(t ∪ t') → P → ℂ)
  haveI := Fintype.ofInjective i hi
  have ce : ∀ j, (Subtype.val ∘ i) j ∈ Submonoid.closure 𝓔 := fun j => (Finset.mem_union.1 (i j).2).elim (@t1 _) (@w368369 _)
  generalize Subtype.val ∘ i = b at sp li ce
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_left _ h⟩, rfl⟩) t2))
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_right _ h⟩, rfl⟩) w740169))
  let L := Fintype.linearCombination ℂ b
  have w164232 : ∀ a x, L a x = ∑ j, a j * b j x := fun a x => Finset.sum_apply _ _ _
  have w479964 : ∀ σ x x', ρ σ x x' → ∀ a, L (σ ∘ a) x' = σ (L a x) := fun σ x x' h a => by
    simp only [w164232, map_sum, map_mul, (cl _ (ce _)).2 σ x x' h, Function.comp]
  have LT : ∀ a, L a ∈ T := fun a => sum_mem fun j _ => T.smul_mem (cl _ (ce j)).1 _
  have w763331 : ∀ a ∈ Metric.sphere (0 : κ → ℂ) 1, L a ≠ 0 := fun a h z => by
    rw [show a = 0 from funext (Fintype.linearIndependent_iff.1 li a z)] at h
    simp at h
  change L r * L s ∈ _ at e
  change L r * L s ≠ 0 at ne
  generalize hE : L r * L s = E at e ne
  obtain ⟨n, hn⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).prod (isCompact_sphere (0 : κ → ℂ) 1)).elim_directed_cover
    (fun n : ℕ => ⋃ x, {p | ‖E x‖ < n * ‖L p.1 x * L p.2 x‖}) (fun n => isOpen_iUnion fun x => isOpen_lt continuous_const (by
      simp only [w164232]; fun_prop)) (fun p h => by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun z => (nz _ (LT p.1) _ (LT p.2) z).elim (w763331 _ h.1) (w763331 _ h.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖E x‖ / ‖L p.1 x * L p.2 x‖)
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hn⟩⟩)
    (directed_of_isDirected_le fun n n' h => Set.iUnion_mono fun x p q => 
      lt_of_lt_of_le q (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (norm_nonneg _)))
  have w236842 : ∀ a a', L a * L a' = E → ‖a‖ * ‖a'‖ ≤ n := fun a a' h => by
    have a0 : ‖a‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, zero_mul])
    have a1 : ‖a'‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, mul_zero])
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (@hn ((‖a‖ : ℂ)⁻¹ • a, (‖a'‖ : ℂ)⁻¹ • a') ⟨by simp [norm_smul, a0], by simp [norm_smul, a1]⟩)
    replace hx : ‖E x‖ < n * ‖L ((‖a‖ : ℂ)⁻¹ • a) x * L ((‖a'‖ : ℂ)⁻¹ • a') x‖ := hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, show L a x * L a' x = E x from congrFun h x,
      norm_smul, ← mul_inv, norm_inv, norm_mul, norm_real, norm_real, norm_norm, norm_norm, ← mul_assoc] at hx
    have := lt_of_mul_lt_mul_right ((one_mul _).trans_lt hx) (norm_nonneg _)
    exact ((lt_mul_inv_iff₀ (by positivity)).1 this).le.trans' (one_mul _).ge
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show s ≠ 0 from fun z => ne (by rw [← hE, z, map_zero, mul_zero]))
  refine ⟨s j, hj, _, Set.finite_range (s j • r), Set.forall_mem_range.2 fun l => w989967 a2 (B := n) fun σ h => ?_,
    fun σ h x x' q => ?_⟩
  · refine le_trans ?_ (w236842 (σ ∘ r) (σ ∘ s) (funext fun x' => ?_))
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (σ ∘ r) l) (norm_le_pi_norm (σ ∘ s) j) (norm_nonneg _) (norm_nonneg _)
    · obtain ⟨x, q⟩ := w020667 σ h x'
      rw [Pi.mul_apply, w479964 σ x x' q, w479964 σ x x' q, ← map_mul, (cl _ e).2 σ x x' q, ← hE]; rfl
  · have := w479964 σ x x' q (s j • r)
    rwa [show σ ∘ (s j • r) = s j • r from funext fun l => h _ ⟨l, rfl⟩, map_smul] at this

theorem w445484 {ι : Type} {σ : ℂ ≃+* ℂ} {a b : ι → ℂ} (h : ∀ I J, σ (a I) * b J = σ (a J) * b I) {I : ι} (z : a I ≠ 0) {r : ℂ}
    (e : b I = r * σ (a I)) (J : ι) : b J = r * σ (a J) :=
  mul_left_cancel₀ ((map_ne_zero σ).2 z) (by rw [h, e]; ring)

variable {D : w063846} (C : D.v410370) (c : w122178 D) {k M : ℕ}
def v401834 (M : ℕ) (i : Fin (C.r M)) (x : w295602 D.n ℝ) : ℂ := C.θ M x i
def Sc (M : ℕ) (σ : ℂ ≃+* ℂ) (x x' : w295602 D.n ℝ) (s r : ℂ) : Prop := s ≠ 0 ∧ r ≠ 0 ∧ (∀ i, v401834 C M i x' = s * σ (v401834 C M i x)) ∧
  ∀ I, v778588 c (v401834 C M ∘ I) x' = r * σ (v778588 c (v401834 C M ∘ I) x)
theorem w403806 (w924829 : w581521.F.w311857) : ∀ f ∈ w902096 D, ∀ f' ∈ w902096 D, (∀ x ∈ D.X, f x * f' x = 0) → (∀ x ∈ D.X, f x = 0) ∨ ∀ x ∈ D.X, f' x = 0 := by
  have ir := (w924829 D ⊤ _ w964983.v715206.w831843).2.2.2.2.2.2.2.1
  rw [show D.v460018 ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (w964983.v715206.w889875.ge trivial)] at ir
  exact fun f a f' b => ir f f' a.1 b.1
theorem v037707 (p : 0 < M) (d : 3 ∣ M) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M) : ∀ x' ∈ D.X, ∃ x, C.w202300 σ 1 M x x' := fun x' h => by
  obtain ⟨x, u', a, b⟩ := (C.ex M σ.symm p d (σ.symm_apply_eq.2 e.symm)).1 x' h
  obtain ⟨u, a', b'⟩ := C.inv _ _ _ _ a
  have := w587449 (w608540 (A := u M)) b
  rw [mul_one] at this
  exact ⟨x, u, a', w917721 (w125699 this) (b' M p)⟩
theorem v081207 (wz : w023450) (w732350 : w563233) (p : 0 < M) (d : 3 ∣ M) (w : v568754.w654877 D M (C.θ M) k) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M)
    {x x' : w295602 D.n ℝ} (h : C.w202300 σ 1 M x x') : ∃ s r, Sc C c M σ x x' s r := by
  obtain ⟨u, m, g⟩ := h
  obtain ⟨hx, hx', s, s0, hs⟩ := (C.ex M σ p d e).2 x x' u m g
  have J := w732350 D C c σ x x' u M k _ (v401834 C M) (v401834 C M) p d m (fun i => ⟨w854350 w i, w854350 w i⟩) fun y y' ⟨v, a, b⟩ =>
    ((C.ex M σ p d e).2 y y' v a (w917721 b g)).2.2
  obtain ⟨I, hI⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x hx).2
  obtain ⟨I', hI'⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x' hx').2
  have := w445484 J hI (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
  exact ⟨s, _, s0, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), congrFun hs, this⟩

theorem v111767 (a2 : w810138.F.w410957) (w924829 : w581521.F.w311857) (wo : v783488.w580855) (wz : w023450) (w732350 : w563233) (p : 0 < M) (d : 3 ∣ M) (w : v568754.w654877 D M (C.θ M) k) :
    ∃ ζ z : ℂ, IsIntegral ℤ ζ ∧ C.ζ M ∈ ℚ⟮ζ⟯ ∧ z ≠ 0 ∧ ∀ σ x x', σ ζ = ζ → C.w202300 σ 1 M x x' →
      ∃ s r, Sc C c M σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨B, al⟩ := C.base M p d
  have S := @v081207 D C c k M wz w732350 p d w
  have w665339 := fun I => w165817 c wo (F := v401834 C M ∘ I) fun _ => w854350 w _
  choose R r1 r2 using fun I => (w.2 _ _).1 (w233756 (w665339 I) k)
  replace r2 : ∀ I, ∀ x ∈ D.X, eval (C.θ M x) (R I) = v778588 c (v401834 C M ∘ I) x ^ k := fun I x h => (r2 I x h).symm
  replace w665339 : ∀ I, v778588 c (v401834 C M ∘ I) ∈ w902096 D := fun I => (w665339 I).1
  replace wz : ∀ x ∈ D.X, ∃ I, v778588 c (v401834 C M ∘ I) x ≠ 0 := fun x h => (wz D M _ _ _ p d B c x h).2
  have w785716 : ∀ i, v401834 C M i ∈ w902096 D := B.w499379
  generalize (c.N + 1) * k + 1 = j at r1 ⊢
  obtain ⟨i₀, h0⟩ : ∃ i, v401834 C M i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ w350410)
  obtain ⟨T, hT, h1⟩ := B.model.w344779 _ w350410
  obtain ⟨I₀, h2⟩ := wz _ w350410
  obtain ⟨m, hm⟩ : X i₀ * ∏ i ∈ T, X i ∈ (Ideal.span ({P : MvPolynomial _ ℂ | ∃ e, P.IsHomogeneous e ∧
      ∀ x ∈ D.X, eval (C.θ M x) P = 0} ∪ Set.range R)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro v w573381
    by_contra q
    simp only [map_mul, map_prod, aeval_X] at q
    obtain ⟨x, hx, s, s0, rfl⟩ := B.model.image v (fun z => q (by rw [z]; simp)) ⟨T, hT, right_ne_zero_of_mul q⟩
      fun e P a b => w573381 P (.inl ⟨e, a, b⟩)
    obtain ⟨I, hI⟩ := wz x hx
    have : eval (s • C.θ M x) (R I) = 0 := w573381 _ (.inr ⟨I, rfl⟩)
    rw [w406886.w145791 (r1 I), r2 I x hx] at this
    exact mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hI) this
  let P := {x // x ∈ D.X ∧ v401834 C M i₀ x ≠ 0 ∧ v778588 c (v401834 C M ∘ I₀) x ≠ 0}
  let u : Fin (C.r M) → P → ℂ := fun i x => v401834 C M i x / v401834 C M i₀ x
  let ρ : _ → P → ℂ := fun I x => v778588 c (v401834 C M ∘ I) x / v778588 c (v401834 C M ∘ I₀) x
  let 𝓣 : Subalgebra ℂ (P → ℂ) :=
    { carrier := {φ | ∃ g ∈ w902096 D, ∃ h ∈ w902096 D, ∀ x : P, g x ≠ 0 ∧ φ x = h x / g x}
      mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm]; rfl⟩⟩
      add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem a b'), fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.add_apply, (e x).2, (e' x).2, div_add_div _ _ (e x).1 (e' x).1]; rfl⟩⟩
      algebraMap_mem' := fun r => ⟨1, one_mem _, _, (w902096 D).algebraMap_mem r, fun x => ⟨one_ne_zero, (div_one _).symm⟩⟩ }
  have kill : ∀ f ∈ w902096 D, (∀ x : P, f x = 0) → ∀ x ∈ D.X, f x = 0 := fun f a b =>
    (w403806 w924829 f a _ (mul_mem (w785716 i₀) (w665339 I₀)) fun x hx => mul_eq_zero.2 (or_iff_not_imp_right.2 fun q =>
      b ⟨x, hx, mul_ne_zero_iff.1 q⟩)).resolve_right fun q => mul_ne_zero h0 h2 (q _ w350410)
  have w198004 : ∀ (x : P) e (Q : MvPolynomial _ ℂ), Q.IsHomogeneous e →
      eval (fun i => u i x) Q = eval (C.θ M x) Q / v401834 C M i₀ x ^ e := fun x e Q h => by
    rw [show (fun i => u i x) = (v401834 C M i₀ x)⁻¹ • C.θ M x from funext fun _ => div_eq_inv_mul _ _, w406886.w145791 h, inv_pow,
      div_eq_inv_mul]
  have w036286 := fun (x : P) I => (w198004 x j _ (r1 I)).trans (congrArg (· / _) (r2 I x x.2.1))
  have ev : ∀ Q, (fun x : P => eval (fun i => u i x) Q) ∈ Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) :=
    w047497 fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have w269440 : (fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) / eval (fun i => u i x) (R I₀)) ∈
      Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) := by
    generalize (X i₀ * ∏ i ∈ T, X i : MvPolynomial _ ℂ) ^ m = Q at hm
    induction hm using Submodule.span_induction with
    | mem Q h =>
      rcases h with ⟨e, a, b⟩ | ⟨I, rfl⟩
      · simp only [w198004 _ e Q a, fun x : P => b x x.2.1, zero_div]; exact zero_mem _
      · simp only [w036286, fun x : P => div_div_div_cancel_right₀ (pow_ne_zero j x.2.2.1), ← div_pow]
        exact _root_.pow_mem (Algebra.subset_adjoin (.inr ⟨I, rfl⟩)) k
    | zero => simp only [map_zero, zero_div]; exact zero_mem _
    | add Q Q' _ _ a b => simp only [map_add, add_div]; exact add_mem a b
    | smul a Q _ b => simp only [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (ev a) b
  have pr : ((fun x : P => eval (fun i => u i x) (R I₀)) * fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) /
      eval (fun i => u i x) (R I₀)) = (u i₀ * ∏ i ∈ T, u i) ^ m := funext fun x => by
    rw [Pi.mul_apply, mul_div_cancel₀ _ ((w036286 x I₀).trans_ne (div_ne_zero (pow_ne_zero _ x.2.2.2) (pow_ne_zero _ x.2.2.1)))]
    simp only [map_pow, map_mul, map_prod, eval_X, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  have w601501 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ x' : P, ∃ x : P, σ (C.ζ M) = C.ζ M ∧ C.w202300 σ 1 M x x' := fun σ e x' => by
    obtain ⟨x, h⟩ := v037707 C p d e _ x'.2.1
    obtain ⟨s, r, -, -, a, b⟩ := S e h
    exact ⟨⟨x, (C.wf _ _ _ _ h.choose_spec.1).1, (map_ne_zero σ).1 (right_ne_zero_of_mul ((a _).symm.trans_ne x'.2.2.1)),
      (map_ne_zero σ).1 (right_ne_zero_of_mul ((b _).symm.trans_ne x'.2.2.2))⟩, e, h⟩
  obtain ⟨z, z0, Z, w617143, w020316, w209388⟩ := v791575 a2 𝓣 (fun f ⟨g, _, h, b, e⟩ f' ⟨g', _, h', b', e'⟩ q => (w403806 w924829 h b h' b'
      (kill _ (mul_mem b b') fun x => by
        have := congrFun q x
        rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm] at this
        exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero (e x).1 (e' x).1))).imp
      (fun q => funext fun x => by rw [(e x).2, q _ x.2.1, zero_div]; rfl) fun q => funext fun x => by
        rw [(e' x).2, q _ x.2.1, zero_div]; rfl) _ (fun σ h => w601501 σ (h _ al)) (by
      rintro _ (⟨i, rfl⟩ | ⟨I, rfl⟩)
      · refine ⟨⟨_, w785716 i₀, _, w785716 i, fun x => ⟨x.2.2.1, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, s0, -, a, -⟩ := S h.1 h.2
        simp only [u, a, map_div₀, mul_div_mul_left _ _ s0]
      · refine ⟨⟨_, w665339 I₀, _, w665339 I, fun x => ⟨x.2.2.2, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, -, w575353, -, a⟩ := S h.1 h.2
        simp only [ρ, a, map_div₀, mul_div_mul_left _ _ w575353]) (ev (R I₀)) w269440
    (pr ▸ _root_.pow_mem (mul_mem (Submonoid.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ =>
      Submonoid.subset_closure (.inl ⟨_, rfl⟩))) m) (pr ▸ Function.ne_iff.2 ⟨⟨_, w350410, h0, h2⟩, pow_ne_zero m
        (mul_ne_zero (div_ne_zero h0 h0) ((Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 h1 i hi) h0)))⟩)
  obtain ⟨ζ, w674330, w399631⟩ := v418731 (w617143.insert (C.ζ M)) (Set.forall_mem_insert.2 ⟨al, w020316⟩)
  refine ⟨ζ, z, w674330, w399631 _ (.inl rfl), z0, fun σ x x' e h => ?_⟩
  have e' := w057925 (w399631 _ (.inl rfl)) e
  have key : ∀ y y' s r, C.w202300 σ 1 M y y' → Sc C c M σ y y' s r → ∀ I, z * eval (C.θ M y') (R I) - σ z * eval (C.θ M y')
      (map (σ : ℂ →+* ℂ) (R I)) = (z * r ^ k - σ z * s ^ j) * σ (v778588 c (v401834 C M ∘ I) y) ^ k := fun y y' s r ⟨_, h, _⟩ a I => by
    rw [r2 I _ (C.wf _ _ _ _ h).2.1, a.2.2.2, show C.θ M y' = s • fun i => σ (C.θ M y i) from funext a.2.2.1,
      w406886.w145791 ((r1 I).map _), ← w201548, r2 I _ (C.wf _ _ _ _ h).1, map_pow]
    ring
  obtain ⟨s, r, a⟩ := S e' h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ := wz x hx
  refine ⟨s, r, a, sub_eq_zero.1 ((mul_eq_zero.1 ((key x x' s r h a I).symm.trans (kill _ (sub_mem ((w902096 D).smul_mem
    (w047497 w785716 (R I)) z) ((w902096 D).smul_mem (w047497 w785716 (map (σ : ℂ →+* ℂ) (R I))) (σ z))) (fun y' => ?_) x' hx'))).resolve_right
      (pow_ne_zero _ ((map_ne_zero σ).2 hI)))⟩
  obtain ⟨y, h⟩ := w601501 σ e' y'
  obtain ⟨s, r, a⟩ := S e' h.2
  have := w209388 σ (fun a m => w057925 (w399631 a (.inr m)) e) y y' h
  have n1 := (map_ne_zero σ).2 y.2.2.1
  have w570428 := (map_ne_zero σ).2 y.2.2.2
  have w074350 := a.1
  simp only [w036286, a.2.2.1, a.2.2.2, map_mul, map_div₀, map_pow, mul_pow] at this
  refine (key y y' s r h.2 a I).trans (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _)
  field_simp at this
  linear_combination this

theorem w824927 {n k : ℕ} {s s' r r' A B t z z' : ℂ} (s0 : s ≠ 0) (s1 : s' ≠ 0) (a0 : A ≠ 0) (w277002 : B ≠ 0) (z0 : z' ≠ 0)
    (a : z * r ^ k = z' * s ^ (n * k + 1)) (b : z * r' ^ k = z' * s' ^ (n * k + 1)) (e : t = s' * A ^ k / B ^ k)
    (h : s ^ n * (r' / B ^ (n * k + 1)) = t ^ n * r / A ^ (n * k + 1)) : t = s := by
  have h1 : s ^ n * r' * A = s' ^ n * r * B := by
    rw [e, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_succ, pow_succ] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg (z * · ^ k) h1
  simp only [mul_pow, ← pow_mul] at h2
  rw [e, div_eq_iff (pow_ne_zero _ w277002)]
  refine mul_left_cancel₀ (mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (n * k) s0) (pow_ne_zero (n * k) s1))) ?_
  linear_combination h2 - s ^ (n * k) * A ^ k * b + s' ^ (n * k) * B ^ k * a

omit C c in
theorem w942977 (a2 : w810138.F.w410957) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (wo : v783488.w580855) (wz : w023450) (w732350 : w563233)
    (sl : SL) : w562011 := fun D C c k w => by
  obtain ⟨ζ, z, w674330, w399631, z0, H⟩ := v111767 C c a2 w924829 wo wz w732350 three_pos dvd_rfl w
  refine ⟨ζ, z, ⟨w674330, w399631⟩, z0, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.w180751 σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, v778588 c (w456816 C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := w476118 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := w476118 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.w387038 (M₁ * M₂ * M) k (w456816 C i) := fun i => w995273 lv d₃ (w854350 w i)
  replace f₁ := fun i => w995273 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => w995273 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.w202300 σ u M x x' → ∀ w (ι : Type) (F F' : ι → w295602 D.n ℝ → ℂ), 
      (∀ i, D.w387038 (M₁ * M₂ * M) w (F i) ∧ D.w387038 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.w202300 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (v778588 c (F ∘ I) x) * v778588 c (F' ∘ J) x' = σ (v778588 c (F ∘ J) x) * v778588 c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    w732350 D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((w234091.v674970 D (w234091.w964141 C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', w917721 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (w542547 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (v481252 D α x) (v481252 D β x') s r → ∀ i, v728589 β k (w456816 C i) x' =
      s * σ (D.w825404 (v083616 α) x) ^ k / D.w825404 (v083616 β) x' ^ k * σ (v728589 α k (w456816 C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [v728589, v728589, show w456816 C i (v481252 D β x') = s * σ (w456816 C i (v481252 D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have w966260 : ∀ x x', C.w202300 σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, v728589 β k (w456816 C i) x' = s * σ (v728589 α k (w456816 C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, w456816 C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, w456816 C i (v481252 D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (w640331 a hx))
    obtain ⟨I, hI⟩ := wz _ (w640331 a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => w456816 C p.1 x * v728589 α k (w456816 C p.2) x)
      (fun p x => w456816 C p.1 x * v728589 β k (w456816 C p.2) x) (fun p => ⟨w186267 (f₀ _) (f₁ _), w186267 (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (w542547 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show w456816 C p.1 y' = s * σ (w456816 C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have w247127 : ∀ γ, (∀ i, D.w750543 (v728589 γ k (w456816 C i))) → D.v463352 D γ → ∀ y ∈ D.X,
        v778588 c ((fun (p : _ × _) x => w456816 C p.1 x * v728589 γ k (w456816 C p.2) x) ∘ fun l => (I' l, j)) y =
          v728589 γ k (w456816 C j) y ^ (c.N + 1) * v778588 c (v401834 C 3 ∘ I') y ∧
        v778588 c ((fun (p : _ × _) x => w456816 C p.1 x * v728589 γ k (w456816 C p.2) x) ∘ fun l => (i, I l)) y = v401834 C 3 i y ^ (c.N + 1) *
          (v778588 c (v401834 C 3 ∘ I) (v481252 D γ y) / D.w825404 (v083616 γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(w072504 c (fun _ _ _ => mul_comm _ _) h).trans (w367182 c hc ce cn (F := w456816 C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (w367182 c hc ce cn (F := fun l => v728589 γ k (w456816 C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (w147461 c hc ce cn (F := w456816 C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := w247127 α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨w694113, w033666⟩ := w247127 β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, w694113, w033666, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (w824927 q.1 q₁.1 (n x hx) (w542547 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (w542547 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.w825404 (v083616 α) x) ^ k / D.w825404 (v083616 β) x' ^ k = t at E ⊢
    change σ (v778588 c (v401834 C 3 ∘ I) (v481252 D α x) * v778588 c (v401834 C 3 ∘ I') x * (v401834 C 3 i x * v728589 α k (w456816 C j) x) ^ (c.N + 1)) * _ =
      σ (v778588 c (v401834 C 3 ∘ I) (v481252 D α x) * v778588 c (v401834 C 3 ∘ I') x * (v401834 C 3 i x * v728589 α k (w456816 C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := w966260 x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := w445484 (J x x' m k _ (Sum.elim (w456816 C) fun i => v728589 α k (w456816 C i)) (Sum.elim (w456816 C) fun i => v728589 β k (w456816 C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := w966260 y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [w128421, w128421, show v778588 c (w456816 C ∘ a.1) x' = r * σ (v778588 c (w456816 C ∘ a.1) x) from q.2.2.2 _, show v778588 c (Function.update (w456816 C ∘ a.1) a.2.1
    (v728589 β (k + 1) (w456816 C a.2.2))) x' = r * σ (v778588 c (Function.update (w456816 C ∘ a.1) a.2.1 (v728589 α (k + 1) (w456816 C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

omit C c in
theorem w225675 (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (w130284 : v783488.w832119) (wz : w023450) (pc : w234091.w516496) (hk : w234091.w678707) (g : w562011) : w876214 :=
    fun D C k w331580 => by
  obtain ⟨c, -⟩ := w130284 D
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k₀, w⟩ : ∃ k, v568754.w654877 D 3 (C.θ 3) k := B.full
  obtain ⟨ζ, z, w674330, -, H⟩ := g D C c k₀ w
  have w219224 : ∀ γ x, D.w825404 γ x ^ k = D.w825404 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, D.w825404 (v930430 D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, D.w825404 (v930430 D γ) x ^ k = D.w825404 (v930430 D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((w331580 i).2 γ a x b).symm.trans ((w854350 w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, w456816 C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ w350410)
    obtain ⟨I, hI⟩ : ∃ I, v778588 c (w456816 C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ w350410).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, w456816 C i₀ x ^ d * w456816 C i x = a := fun i => by
      have f := w186267 (w233756 (w854350 w i₀) d) (w854350 w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← v930430, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), w406886.w145791 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((w367182 c hc ce cn (F := w456816 C ∘ I) w350410
      (w233756 (w854350 w i₀) d).1.1 fun _ => (w854350 w _).1.1).symm.trans ((w072504 c (F' := fun l _ => a (I l)) (fun l => ha _)
        w350410).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := v099498 c hc ce w350410
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.v132842 D.y₀)ᵀ * w825663 D.L ℂ * 1 = 0 := w307637 fun u v => by
      rw [← v783488.w505966.w156724, ← v783488.w505966.w201046, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (w450018 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [w063846.w825404, e2]
  refine ⟨ζ, w674330.1.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (w234091.w964141 C) (w234091.w964141 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, w136914⟩ := C.inv _ _ _ _ m
  have c1 : w234091.w966720 u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : w234091.w966720 v := (C.wf _ _ _ _ m').2.2.2.1
  have := w234091.w254000 (v := fun _ => 1) fun N p => w234091.w641549 (w136914 N p)
  rw [w234091.w001372, w234091.w762015] at this
  obtain rfl : β = β' := w234091.w230366 (by
    rw [← mul_one (w234091.w693447 β), ← this, ← mul_assoc, ← (w234091.w394899 c1 c2).1 l, (w234091.w394899 c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, w608540⟩
  rw [w219224, w219224, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end w581521.w624951.P
