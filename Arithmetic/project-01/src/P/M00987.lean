import P.M94952
import P.M39338
import P.M37638
import P.M80050
import P.M12610

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : w811617 (Fin g) →+ v790910.w207321 A}

variable (ε A) in
def w409063 (γ : v419327 K) : Prop := (∀ P : v790910.w207321 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def w371044 (γ : v419327 K) : Prop := ∃ F, w750543 X.Ω 1 F ∧ (∀ l, π l = 0 → v159054 1 (v382633 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (v382633 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (w419095 a b)) = ε (w419095 (U a) (U b))

open CategoryTheory in
theorem w269095.w788783 [NumberField K] (h : w269095 A X π) {γ : v419327 K} (f : w409063 A ε γ) : w371044 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.w464246
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := v790910.w300491.map A (i := algebraMap K w340002) e rfl
  replace hπ : ∀ a, io (π a) = j (v382633 a) := hπ
  have inj : Function.Injective io := v790910.w350878 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w632472 A e} (q : n • y = 0) : ∃ P, io P = y :=
    v790910.w996960 (v790910.w491231 v490912) rfl z q
  have fx (σ : w217432.v050344 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w217432.v050344 (e '' K) →* Module.End ℤ (w632472 A e) :=
    { toFun σ := (w391106 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 (RingHom.id ℂ) ≫ P.v207258 = _
        simp [v790910.w756521])
      map_mul' σ τ := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v207258 =
          v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 (τ.1 : ℂ →+* ℂ) ≫ P.v207258
        simp [v790910.w756521]) }
  have w733344 (σ : w217432.v050344 (e '' K)) (ν : v419327 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := v790910.w300491.ext (by
    change v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 e ≫ _ =
      v790910.w756521 e ≫ v790910.w756521 (ν.1 : w340002 →+* w340002) ≫ _
    rw [← Category.assoc, ← Category.assoc, v790910.v739701.w463656, v790910.v739701.w463656]
    congr 2
    exact RingHom.ext q)
  have ga : J.w950745 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.w069986 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := v790910.w253155 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w488465 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.v650697 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := w944604 e γ.1
  have w357546 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := w880104 ga ⟨σ, J.w672824.v817048 w357546⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, w733344 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.w457948.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.w672824.conj ga w357546
  obtain rfl := J.w672824.w637096 ga w357546 (J.w672824.w017650 w357546 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N w314287 => ?_⟩
  · rw [w044140, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • v382633 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← w044140, ← hπ, ha, map_zero]
  have w079641 : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := w681900 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (w079641 _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, v382633 (((m : ℚ)⁻¹ • U₁) a) = U (v382633 a) := fun a => by
    rw [LinearMap.smul_apply, w742715, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.w457948.sg.w202960
    (X.w457948.sg.w499379.v887515.ext_on w602049 continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := w663529.w831424 hx
      exact (X.w457948.w456816 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (v382633 a) (w079641 _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← w044140, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (w733344 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.w457948.w456816, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [w521204.w582664, LinearMap.mk₂_apply] at this
    simp only [map_smul, w561525.w370283, w561525.w542873] at this
    rw [← hσ, X.w457948.ex, X.w457948.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← w076094,
      ← w076094, v, v]
    convert this using 3 <;> push_cast <;> ring

end w357067.w664428

end
