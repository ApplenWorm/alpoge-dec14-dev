import P.M63508
import P.M63722
import P.M76406

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.M
open Matrix w581521.w234091 w581521.Z.v080436 Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open w810138 (w478944)
open w810138.F (v343061 w340002 v089376)

section
variable {ι A : Type} [Fintype ι]
lemma w568657 {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, w065886 E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : w065886 E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.w760238 p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.w309456 p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma w755041 {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma v054060 (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have w236842 : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (w236842 P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.w844245 pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma w220534 {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma w190890 {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma w680848 {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : w598494 s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : w509195, (∀ a ∈ w340002, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.w853200.2 (fun Q q => ?_) P (Z.A.w428507 ι _ P k)
  let φ : w340002 →+* V.toSubring := (algebraMap w340002 ℂ).codRestrict _ fun a => w190890 h (Z.A.w119897 a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap w340002 ℂ from RingHom.ext fun a => f _ (Z.A.w119897 a)] at e
  exact e.symm
end

variable {D : w063846} {C : D.v410370} {σ τ : w509195} {x x' y y' : w295602 D.n ℝ} {u w : ℕ → w427199 D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def w926895 : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (v343061 (C.θ M) c₀ x) (v343061 (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (w654583 : 3 ∣ M)
include M0 w654583
lemma w118672 (m : C.w180751 σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : w509195, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (v343061 (C.θ M) c₀ x i))
      (v343061 (C.θ M) c₀ x)) (P k) = 0) ↔ (w964141 C).w202300 τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 w654583 m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 w654583 (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : w217210 M (v M * t M) (u M) := mul_one (u M) ▸ w587449 v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, w575353, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (v343061 (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, v343061, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := w478944 (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 w654583).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((v674970 D (w964141 C) _ _ _ _ m₃).2.2.1 β (w912113 w654583 g)).1,
      one_mul (u M) ▸ w587449 (w751940 g) c₃⟩, fun k => ?_⟩)
  · have q : v343061 (C.θ M) c₀ x = ((A *ᵥ v343061 (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ w575353]; exact funext k)
    generalize (A *ᵥ v343061 (C.θ M) c₀ x) c₀ / r = b at q
    rw [w489201, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ v343061 (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (v343061 (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, w489201]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, v343061, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (w964141 C).w299202 M0 w654583 (w641549 (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (w964983.P.v834731 x).symm⟩
  exact ⟨β, g, k⟩
lemma w391106 (h : ∀ a ∈ w340002, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.w180751 τ x x' t ∧ w217210 M (t M) 1 ∧ v089376 D.X (C.θ M) τ x x' ∧ v089376 D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 w654583 (h _ (w392296 C M0 w654583))
  obtain ⟨x', t, w456038, w475049⟩ := ex.1 x m
  exact ⟨x', t, w456038, w475049, ex.2 _ _ _ w456038 w475049,
    (C.ex 3 τ three_pos dvd_rfl (h _ (w392296 C three_pos dvd_rfl))).2 _ _ _ w456038 (C.wf _ _ _ _ w456038).2.2.1⟩
lemma v892529 (cn : w964983.w731612) (w130284 : v783488.w832119) {z} (h : w065886 (w926895 c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = v343061 (C.θ 3) c₁ y) :
    ∃ γ ∈ D.w499190 3, C.θ M (v089970 γ y) c₀ ≠ 0 ∧ v343061 (C.θ M) c₀ (v089970 γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := w130284 D
  have B := (C.base M M0 w654583).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (w568657 (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.w344779 x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, w223984, y2, w501625⟩ := w530983 B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have w822701 := (w638825 cn c w597340 (fun γ g => ⟨γ, w912113 w654583 g, (one_mul _).trans (mul_one _).symm⟩) C M0 w654583 (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (v343061 (C.θ 3) c₁) (w129485 x).symm⟩)) w223984 y2 w501625).trans
      (congrArg _ (w129485 y))
    exact ⟨y, w223984, y2, (div_ne_zero_iff.1 ((congrFun w822701 c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← w501625, ← w822701]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (v343061 (C.θ M) c₀ x) (v343061 (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (w462446 C).model.w344779 y m
  obtain ⟨g, x, w223984, y2, w501625, w822701, w372155⟩ := w860588 c (w462446 C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((w462446 C).sep _ m _ w223984).1 (w416847 n w822701 (congrFun (w372155.trans e)))
  obtain ⟨β, w747348, w583709⟩ := v500975 M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem w747348 d, ?_⟩
  rw [w964983.P.w963817]
  refine w063876 c B (w308752 w747348 w223984) (w269347 w747348 w501625) (x := q) ((hq.and w583709).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := w031811 B a.2 a.1.1
  rwa [inv_inv, w964983.P.w963817] at this
lemma w893040 (m : y ∈ D.X) : ((fun γ => v343061 (C.θ M) c₀ (v089970 γ y)) '' D.w499190 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => v343061 (C.θ M) c₀ (v089970 (Classical.epsilon fun γ => γ ∈ D.w499190 3 ∧ w744206 M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.w499190 3 ∧ w744206 M β.1 = w744206 M γ.1) ⟨γ, g, rfl⟩
  have := w849590 (c₀ := c₀) (w031811 (C.base M M0 w654583).1 ((w257436 b g).2 (w014140.2 e)) (w308752 g m))
  rw [← w964983.P.w963817, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma w285143 {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : w427199 n ℤ_[p], ∀ j, ∃ i ≥ j, w293067 j (of (g i)) = w293067 j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), w205480.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem w798515 (cn : w964983.w731612) (w130284 : v783488.w832119) : w568173 := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.w499190 3, ∀ (σ σ' : w509195) (a a' : w427199 D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → w704268 C σ y y a → w704268 C σ' y' y' a' → w293067 j (a' * v116123 γ.1) = w293067 j (v116123 γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := w285143 fun j => v116123 (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, w798179.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 w560602 => w915738 fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact w222897 l (H i σ σ' a a' a1 a2 a3 w560602)
  intro j
  have M0 := w353001 (p := p) (j := j)
  have w654583 := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (w462446 C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (w462446 C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := w372730 V ((C.base _ M0 w654583).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := v892529 (c₀ := c₀) M0 w654583 cn w130284 (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => w680848 f q _ fun τ t => by
    obtain ⟨x, _, -, -, w630743, w367541⟩ := w391106 (C := C) M0 w654583 t m
    exact k _ ⟨x, w630743.2.1, (w949594 w630743 _).2 n0, (w949594 w367541 _).2 n, funext (Sum.rec (w217535 w630743 c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (w217535 w367541 i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 w560602 => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := w118672 M0 w654583 k c₀
  have z0 := (C.base _ M0 w654583).2
  have w617143 : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, w190890 q z0⟩ z0).symm).trans ((a2 _ ⟨_, w190890 q w617143⟩ rfl).trans (f _ w617143))) _
    (w308752 g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (w680848 f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, w247127, w187560, w630743, -⟩ := w391106 (C := C) M0 w654583 t m
      obtain ⟨w', w850106, w392929⟩ := C.inv _ _ _ _ w247127
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (w392296 C M0 w654583)).symm)).trans (t _ (mem_algebraicClosure_iff.2 w617143))) x w630743.2.1 ((w949594 w630743 _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ w850106 k) w247127, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (w217535 w630743 c₀ k).symm).symm) (w217535 w630743 c₀)
      have := w917721 (w125699 (w587449 w608540 w187560)) (w392929 _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using w587449 w187560 (w587449 (w608540 (A := u (3 * p ^ j))) this)
  have w531508 := w829195 g w560602
  rw [map_mul _ _ a, w668018 a3 k M0 (dvd_mul_left _ _) w608540, ← w668018 w531508 v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem w365027 (cn : w964983.w731612) (w130284 : v783488.w832119) : w017715 := fun D C p _ v y i η m n w512593 => by
  by_contra! H
  choose x x1 w838305 H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := w941031 (p := p) (n := D.n) w512593
  have M0 := w353001 (p := p) (j := j)
  have w654583 := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 w654583 d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 w654583
  have w382937 : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (v343061 (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall w382937)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((w838305 k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := v054060 v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (v343061 (C.θ M) c₀ (x k)) (v343061 (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((w838305 k l).le.trans (o k)))⟩) ((w893040 (c₀ := c₀) M0 w654583 m).image (Sum.elim · (v343061 (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = v343061 (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (v343061 (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (w838305 k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := v892529 (c₀ := c₀) M0 w654583 cn w130284 (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (v089970 γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [v343061, z, a.1]))
  choose σ a a' s1 s2 w624511 w886459 using fun k => H k _ (inv_mem g)
  have w407511 := fun k => w829195 g (s2 k)
  have w215507 := fun k => w829195 g (w624511 k)
  simp only [← w964983.P.w963817, mul_inv_cancel, w964983.P.v834731] at w215507
  choose u u1 _ using id w407511
  choose w w247127 _ using id w215507
  obtain ⟨k₀, hk⟩ := w220534 (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), w744206 M (u k M), w744206 M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := w118672 M0 w654583 (w247127 k₀) c₀
  obtain ⟨u', w780697, w991243⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (w308752 g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (w755041 v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (v343061 (C.θ M) c₀ (x k) l)) (v343061 (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (v343061 (C.θ M) c₀ (v089970 γ y) l)) (v343061 (C.θ M) c₀ (v089970 γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (w217535 ((C.ex M ((σ k).trans (σ k₀).symm) M0 w654583 ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) w780697)
            (w917721 (w587449 w608540 (w014140.2 e.2.1)) (w991243 M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, w247127 k, w014140.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (w668018 (w215507 k₀) (w247127 k₀) M0 d w608540).trans (w668018 (w407511 k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map v116123).map (w293067 j)).mul_right_inj, ((γ⁻¹.isUnit.map v116123).map (w293067 j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := w886459 k₀
  exact (hj _ _ e k k').not_ge l

end w581521.w245920.M
