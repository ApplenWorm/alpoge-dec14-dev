import Mathlib.Algebra.Category.Grp.AB
import P.M08743
import P.M52096

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {π : w882018 (Fin g) →+ w316265 A}

private theorem w730921 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem w445636 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, w244397 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, w244397 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [w244397, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem w220227 {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := w730921 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem w006492 {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : w340506 (Fin g) →+ G} {φ : w581640 (e '' K) →* Module.End ℤ G}
      (h : v935882.w433223 Ω j φ)
    (σ : w581640 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (w269440 : ∀ x : w340506 (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, v935882.w742722 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have w357546 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (v935882.w573866 h w357546 (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (v935882.w168706 w357546 ha _).2 ((w269440 _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, w269440, add_sub_cancel, smul_comm, w269440]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem w725768 [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : w340506 (Fin g) →+ G} {φ : w581640 (e '' K) →* Module.End ℤ G}
      (h : v935882.w433223 Ω j φ)
    (σ : w581640 (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    v935882.w870610 j φ (w932293 g) σ.1 := by
  have w357546 : ∀ s : w581640 (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => v935882.w355667 h (w357546 (σ ^ n))
  have pr := fun n => v935882.w264080 (w357546 _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := v935882.w846837 h
  obtain ⟨γ, hγ⟩ := w220579 e (w357546 σ)
  obtain ⟨k, w450000, hk⟩ := w510967 S γ.1
  have w857491 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have w277002 := v935882.w773742 h (w357546 _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (w857491 0))
  have w601501 := v935882.w773742 h (w357546 _) (pr k) (hS (γ ^ k) hk _ (w857491 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (w070192 g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (w070192 g)))
        (h.ker.1.trans (w381805
        (G := (Submodule.span ℤ (Set.range (w070192 g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => w730921 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := w370329 β w450000 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [w601501, ← w277002]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, w617143, w020316⟩ := w445636 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at w020316
    have w269440 : ∀ x : w340506 (Fin g), (8 * m) • c • x = x :=
      hc ▸ v935882.w968668 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (w269440 _).symm ▸ x.2
    obtain ⟨W, hW⟩ := w006492 h σ f w269440
    refine w220227 (W := W) (t := t) (hm ▸ fun n x y => w617143 _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (v935882.w573866 h (w357546 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (v935882.w573866 h (w357546 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (v935882.w168706 (w357546 _) ha _).2 (d0 _)
    have w277002 := (v935882.w168706 (w357546 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 w277002 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 w277002 (v935882.w201859 ha (hW x))
      (v935882.w201859 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← w020316, ← w020316]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, w367983 (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (w315317 r)⟩
    ⟨_, hm _ (w315317 s)⟩).trans (by rw [key, ← hβ]), w277002] at this

end w403962.w864268.w552837

end

end

section
open w403962.w393261 w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A}

variable (ε A) in
def w075739 (γ : w558530 K) : Prop :=
  (∀ P : w316265 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def w164393 (γ : w558530 K) : Prop :=
  ∃ F, w547856 X.Ω 1 F ∧
  (∀ l, π l = 0 → w360844 1 (w940000 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (w940000 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (w126535 a b)) = ε (w126535 (U a) (U b))

open CategoryTheory in
theorem w054684.w243049 [NumberField K] (h : w054684 A X π)
    {γ : w558530 K} (f : w075739 A ε γ) : w164393 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.w464246
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := w765524.w560990 A (i := algebraMap K w456366) e rfl
  replace hπ : ∀ a, io (π a) = j (w940000 a) := hπ
  have inj : Function.Injective io := w973172 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w967473 A e} (q : n • y = 0) : ∃ P, io P = y :=
    w653375
      (w358375 w600479) rfl z q
  have fx (σ : w581640 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w581640 (e '' K) →* Module.End ℤ (w967473 A e) :=
    { toFun σ := (w615280 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => w765524.ext (by
        change w894328 (RingHom.id ℂ) ≫ P.v036027 = _
        simp [w894328])
      map_mul' σ τ := LinearMap.ext fun P => w765524.ext (by
        change w894328 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v036027 =
          w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 (τ.1 : ℂ →+* ℂ) ≫ P.v036027
        simp [w894328]) }
  have w733344 (σ : w581640 (e '' K)) (ν : w558530 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := w765524.ext (by
    change w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 e ≫ _ =
      w894328 e ≫ w894328 (ν.1 : w456366 →+* w456366) ≫ _
    rw [← Category.assoc, ← Category.assoc, w261056, w261056]
    congr 2
    exact RingHom.ext q)
  have ga : v935882.w433223 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := w865296 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w220579 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.w000105 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := w475140 e γ.1
  have w357546 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := w725768 ga ⟨σ, v935882.w540858 w357546⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, w733344 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.w457948.ex, w244397, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := v935882.w355667 ga w357546
  obtain rfl :=
    v935882.w773742 ga w357546
    (v935882.w264080 w357546 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N w314287 => ?_⟩
  · rw [w320537, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : w340506 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • w940000 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← w320537, ← hπ, ha, map_zero]
  have w079641 : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := w252033 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (w079641 _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, w940000 (((m : ℚ)⁻¹ • U₁) a) = U (w940000 a) := fun a => by
    rw [LinearMap.smul_apply, w691579, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.w457948.sg.w071314
    (X.w457948.sg.w515119.v887515.ext_on w573691
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := w877994 hx
      exact (X.w457948.w456816 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (w940000 a) (w079641 _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← w320537, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (w733344 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.w457948.w456816, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [w932293, LinearMap.mk₂_apply] at this
    simp only [map_smul, w478646, w844390] at this
    rw [← hσ, X.w457948.ex, X.w457948.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← w904622,
      ← w904622, v, v]
    convert this using 3 <;> push_cast <;> ring

end w403962.w864268.w552837

end

end
