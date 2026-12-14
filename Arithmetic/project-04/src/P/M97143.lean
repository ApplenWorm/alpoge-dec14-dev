module
public import P.M08740
public import P.M73365
public import P.M25666
public import P.M38574
import P.M22490
import P.M20311
import P.M47726
import P.M66847
import P.M92674
import P.M48498

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private theorem w949578 (ht : t ≠ 0) {N : ℕ} (hN : p ∣ N) {σ : ℍ} (hσ : 1 / 3 < σ.im) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t),
      (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N else 0) *
        (w510283 1 ψ σ / ModularForm.discriminant σ) ^ N =
      (p : ℂ) ^ (12 * N * (Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ ψ 1 0 = 0).card) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hg := w021741.v227210 (s := Finset.univ.filter fun ψ : w892617 p => ψ.det = t) fun ψ _ =>
    (w021741.const (pow_ne_zero (if ψ 1 0 = 0 then 12 * N else 0) hp)).mul (w174056 1 ψ hN)
  refine (hg.w544771 (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ).trans ?_
  · have hb := w248367 (t := t) (U := g.1.map (↑))
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2 det_one
    refine (Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_).symm
    have h := congrArg (· ^ N) (w341932 ((Finset.mem_filter.1 hψ).2 ▸ ht) g τ)
    simp only [mul_div_assoc, mul_pow, ← pow_mul, ite_mul, zero_mul] at h
    rw [Matrix.mul_one, h]
  · simp only [mul_one, Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, smul_eq_mul, mul_comm (12 * N)]

private theorem w671479 {ι : Type*} (s : Finset ι) (f : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private theorem v674023 {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : ∀ᶠ τ in atImInfty, f τ = g τ) (τ : ℍ) : f τ = g τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 h
  obtain ⟨σ, hσ⟩ := (show ∀ᶠ z in atImInfty, Y < z.im from
    tendsto_comap.eventually (eventually_gt_atTop Y)).exists
  refine sub_eq_zero.1 (congrFun (eq_zero_of_frequently (τ := σ) (hf.sub hg)
    (Eventually.frequently ?_)) τ)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_lt continuous_const continuous_im).mem_nhds hσ)] with z hz
  exact sub_eq_zero.2 (hY z (le_of_lt hz))

private theorem w392829 {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ => ∏ i ∈ s, f i τ :=
  Finset.prod_fn s f ▸ MDifferentiable.prod h

private theorem w435115 : MDiff w949631 :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

private theorem w813958 (a : ℂ) : ∀ᶠ τ in atImInfty, w949631 τ ≠ a :=
  (w243448.w898086.eventually_ne_atTop ‖a‖).mono
    fun _ h h' => h (congrArg norm h')

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : w892617 p → Fin r → Fin r → w012249 p} {R : w892617 p → ℍ → ℍ → ℂ}

private theorem w778843 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem w417468 (w513829 : w871048) (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : w699184 c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t), R ψ τ σ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
          (w949631 τ - w949631 (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * w121813 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN := H.w021521.1
  obtain ⟨Y₁, w019538⟩ := w582644 H
  obtain ⟨Y₂, w049951⟩ := w891439 (p := p) w513829
  choose! u hu using w049951
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have w645331 : 1 / 3 < σ.im := by linarith
  have w873795 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set O := Finset.univ.filter fun ψ : w892617 p => ψ.det = t
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * w121813 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then w715758 t c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ w927908 k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [w927908, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(w021865 _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(w021865 _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (w021741.v227210 (s := O) fun ψ hψ =>
    (((((w989758 (-w070543 0 c ψ m₀)).mul (w021741.const (zpow_ne_zero
      (-w070543 1 c ψ m₀) (qParam_ne_zero (h := p) σ)))).mul (w019538 σ
      (by linarith [le_abs_self Y₁]) ψ (Finset.mem_filter.1 hψ).2)).pow 24).mul
      (w174056 0 ψ hN)).mul (w021741.const (mul_ne_zero (pow_ne_zero
      (if ψ 1 0 = 0 then 12 * N₀ else 0) hp) ((w174056 1 ψ hN).ne_zero σ w645331)))).mul
    ((w021741.v227210 (s := Finset.Icc 1 m₀) fun k hk => w021741.v227210 (s := w927908 k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ w873795).1.pow E))
  obtain ⟨g, w799495, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ w021741 p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
    (w949631 τ - w949631 (ρ x)) ^ e x with hM
  have w588167 : MDiff M := w392829 fun _ _ => w392829 fun _ _ =>
    (w435115.sub mdifferentiable_const).pow _
  have w528665 : MDiff fun τ => ∏ ψ ∈ O, R ψ τ σ :=
    w392829 fun ψ hψ => (w778843 h (Finset.mem_filter.1 hψ).2 σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → w949631 τ ≠ w949631 σ → ∏ ψ ∈ O, R ψ τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ ∈ O, w603106 c ψ m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ w927908 k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (w949631 τ - w949631 σ)) ^ E := by
      rw [← (hu σ w873795).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (w403235 H _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ ∈ O, (w949631 τ - w949631 σ) ^ w520912 c ψ m₀ = (w949631 τ - w949631 σ) ^ E := by
      rw [w671479 _ _ hj', w714085 H, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [w799495]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC ψ (Finset.mem_filter.1 hψ).2 τ σ
      ((hB ⟨ψ, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, w189312, w177813,
      mul_div_mul_comm]
    ring
  have w646646 : ∀ᶠ τ in atImInfty, M τ * (w949631 τ - w949631 σ) ≠ 0 := by
    filter_upwards [w813958 (w949631 σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (w927908 k)).2 fun x _ =>
        w813958 (w949631 (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have w977443 := fun τ => hg.w544771 (τ := τ)
    (N := fun τ => (∏ ψ ∈ O, R ψ τ σ) * (w949631 τ - w949631 σ)) (M := fun τ => M τ * (w949631 τ - w949631 σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, w340991])
    (w588167.mul (w435115.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using w646646.exists) fun τ hτ => ?_
  · refine v674023 w528665 (mdifferentiable_const.mul w588167) ?_
    filter_upwards [w813958 (w949631 σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, w977443 τ h₂, ← w949578 ht hN w645331]
    congr 1
    have h1 := w403235 H 0 σ
    have h2 : ∀ ψ : w892617 p, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ w205162 c ψ a b d =
          qParam p σ ^ w070543 1 c ψ m₀ := fun ψ => by
      simp only [w070543, ← w671479 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (w070543 1 c ψ m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · have hb := w248367 (t := t) (V := γ.1.map (↑)) det_one
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).2
    rw [w340991, Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_]
    rw [Matrix.one_mul]
    exact (h.w635701 ψ γ 1 τ σ (Finset.mem_filter.1 hψ).2).2
  · by_cases hj : w949631 τ = w949631 σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem w699184.prod_eq (w513829 : w871048) (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : w699184 c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t), R ψ τ₁ τ₂ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : w892617 p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
          (w949631 τ₁ - w949631 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * w121813 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine v674023 (w392829 fun ψ hψ =>
    (w778843 h (Finset.mem_filter.1 hψ).2 τ₁).2) (mdifferentiable_const.mul
      (w392829 fun k hk => w392829 fun x hx => ?_))
    ((w417468 w513829 H ht h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [w927908, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (w435115.comp (w799447 _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

end w387988
