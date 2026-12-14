import P.M15994
import P.M73892

noncomputable section
namespace w439130.w611278.Dual.w325476

open w242173.K w217432 v790910 w239205.T w123946 w892023 w357067 w357067.w664428 Matrix Filter Topology w595962

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w699486 (Ω : Matrix (Fin g) (Fin g) ℂ) (b : w811617 (Fin g)) :
    w242173.K.w443008 Ω (v382633 b) = Dual.w443008 Ω (Sum.elim b.1 b.2) := by
  rw [Dual.w443008, fromCols_mulVec, one_mulVec, w242173.K.w443008]
  congr 2 <;> exact funext fun i => by simp [re, w040329]

theorem w997526 {a : V (Fin g)} (h : a ∈ w433119 g) : w242173.K.w443008 Ω a ∈ v610481 Ω := by
  obtain ⟨l, rfl⟩ := w118873.1 h
  exact ⟨Sum.elim l.1 l.2, (w996971 Ω (Sum.elim l.1 l.2)).symm⟩

theorem w232829 {M : ℕ} (b : w529675 (Fin g) M) : ∃ r : ℚ, w855666 b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [w855666, v749107, w040329, dotProduct]⟩

theorem w013420 (s : w421579 Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : w529675 (Fin g) 4,
    w304546 4 Ω ((4 : ℂ) • z) b = κ * (w855666 b * w619250 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := w637125 (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (w040329 a.1 ⬝ᵥ w242173.K.w443008 Ω a)), mul_ne_zero d₀ (w561525.w714227 _), fun b => ?_⟩
  have v := congrFun (s.w176660 4 a) b
  simp only [w242173.K.v821038, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← w371225, hd, w791820 s, v]
  push_cast
  ring

theorem w113398 {e : w340002 →+* ℂ} {c : ℂ} {E : ℚ → w340002} {θ : w811617 (Fin g) → w340002} (w457948 : w558391 e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : w811617 (Fin g)) : w717140 (w619250 4 Ω) σ (w242173.K.w443008 Ω (v382633 a)) (w242173.K.w443008 Ω (v382633 a)) := by
  have c₀ : c ≠ 0 := (w335630 w457948 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : v821038 4 Ω (v382633 a) b = c * e (w972854 4 E θ a b) := by
    rw [← w407663.w689758, w123946.w972854, w123946.w972854, map_mul, w457948.ex, w457948.w456816, mul_left_comm]
  refine w221340 w457948.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem w403463 (s : w421579 Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : w717140 (w619250 4 Ω) σ z w)
    (hw : w - w' ∈ v610481 Ω) : w717140 (w619250 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((w037338 s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end w439130.w611278.Dual.w325476

namespace w439130.w611278.Dual

open w242173.K w217432 v790910 w239205.T w123946 w892023 w357067 w357067.w664428 Matrix Filter Topology w595962 w325476 AlgebraicGeometry

theorem w056924 : w325476 := by
  intro _ K M _ A ε g X π w774495
  obtain ⟨j, t, hπ⟩ := w774495.w464246
  obtain ⟨U, w684822, u', N, hx, hN, w844594⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.w867373
  let u : (Fin g → ℂ) →+ A.v566686 ((algebraMap w687479 ℂ).comp (algebraMap K w687479)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact w844594 a
  have w577635 (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := v790910.w350878 B (i := algebraMap K w340002) (algebraMap w687479 ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [w577635] at hz
    obtain ⟨l, hl⟩ := w118873.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (w996971 X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.w443008]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.w443008 X.Ω fun j => (m : ℚ) * n j) = m • w502884 (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, w996971, Dual.w443008, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [w577635, e]
    exact hm _ (w118873.2 ⟨_, rfl⟩)
  · have hx' : w864268.w420814 (A := A) w684822 u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.w357069 O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (w410991 hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : w340002, τ (algebraMap w687479 ℂ x) = algebraMap w687479 ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap w687479 ℂ x) = algebraMap w687479 ℂ x := fun x _ => h₁ x
    have w560527 (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : w391106 B hσ (j a) = j a') :
        w717140 (w619250 4 X.Ω) τ (w242173.K.w443008 X.Ω a) (w242173.K.w443008 X.Ω a') := by
      rw [w866251 h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := w663529.w831424 ((w118873.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine w403463 s (w113398 X.w457948 h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact w997526 (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.w069986 (w391106 B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', w577635]
      rfl
    · have w320200 := w926444 (hσ := hσ) t w560527 ha'.symm
      rw [← hP, P.apply_symm_apply] at w320200
      obtain ⟨d, hd⟩ := w320200
      obtain ⟨κ, w568087, hκ⟩ := w013420 s z
      obtain ⟨κ', w389144, hκ'⟩ := w013420 s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := w232829 b
      have fix : τ (w855666 b) = w855666 b := by rw [hr, ← X.w457948.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (w304546 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← w699486, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end w439130.w611278.Dual
