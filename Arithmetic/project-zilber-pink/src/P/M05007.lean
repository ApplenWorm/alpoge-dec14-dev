import P.M34963
import P.M90045

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.LT.A w933418.w959494 Complex Submodule
open Top (v930451)
variable {D : w063846} {E : Top.w559729} {p : v930451 D E} (a : p.v783589) (j : Fin p.m)
include a

theorem w046821 (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem w653426 (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, w419095, -, σ, h⟩ := p.w698839 j
  refine Set.eq_univ_iff_forall.1 ((p.P j).w133764.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := w046821 a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ w419095 i k] using congrFun e k
theorem w587077 {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := w808713 (p.P j) h
  obtain ⟨σ, w⟩ := w653426 a j l
  obtain ⟨ρ, e⟩ := w046821 a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem w607510 {x} (h : ∀ σ, B D.L (S σ (v337716 D.y₀)) x = 0) : x ∈ T p := (w468405 p).2 fun j τ i => by
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  have t := w881442 (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (w795240 _ i) (t.e0 i) ⟨w320162 p j _ _ (w706950 i), fun l => by
    obtain ⟨σ, w⟩ := w653426 a j l
    obtain ⟨ρ, e⟩ := w046821 a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : w509195) v (m : ℤ), B D.L (v337716 D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • v337716 D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← w225435 σ v, ← w474321, map_smul, LinearMap.smul_apply, u, smul_smul, w768669, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (w375690 (p.P j) σ i)
    have w045498 := fun σ i => y σ _ (-(p.P j).μ σ i) ((w641150 (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • v337716 D.y₀) - S ρ.symm (-I • v337716 D.y₀) - ((p.P j).μ σ l : ℂ) • v579514 (p.P j) l) v = 0 :=
      w413617.1 (w351015 w994386 fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, w045498, t.he, t.v229546, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : w509195, B D.L (S σ (-I • v337716 D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [w750149, w589823, w768669, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have w456038 := k _ (w320162 p j (S τ.symm x) _ (w706950 i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, w707046 (S _ (-I • v337716 D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at w456038
    rw [sub_sub_cancel, mul_comm, mul_smul] at w456038
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) w456038.symm⟩
  exact ⟨τ c, by rw [← w768669, e, w474321, w233855]⟩
omit a
variable {𝔱 : w508236 D.n} {l : ℕ} {H : w692049.w555103 D.n l} {P : w427199 D.n ℂ} (m : w558391 D 𝔱 H P) {o : Fin D.n}
include m
theorem w558391.w674330 (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem w558391.w842588 {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem w558391.v024928 (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [w532108, w532108, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem w558391.v989661 (i) : P *ᵥ w779527 i ≠ 0 := fun u => w243598 (m.w842588 (u.trans (mulVec_zero P).symm))
theorem w558391.w662521 (w012489 : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ w779527 o) = c • P *ᵥ w779527 i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ w779527 o = S σ (P *ᵥ w779527 o) := by
    rw [← mulVec_mulVec, m.w674330, w768181, show S σ (w779527 o) = w779527 o from funext fun i => show σ (w779527 o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact w699584 (m.v989661 o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).v345744 v ((m.sj σ).w312908 v w012489), mulVec_smul]⟩
include a
theorem w581413 {h} (u : h ∈ w757551 H) : P *ᵥ h ∈ T p := w607510 a fun σ => by
  have : S σ (v337716 D.y₀) ∈ v015092 𝔱 := w121806 (V := (v015092 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.v083616 v) ∈ v015092 𝔱 by
    rw [show S σ (LT.A.v083616 v) = LT.A.v083616 v from funext fun i => map_ratCast σ _]; exact w783293.2 w) (w021289.2 m.w641148.1.2.2)
  rw [← m.w674330 (S σ _)] at this ⊢
  rw [← m.v024928, w071410 m.σ ((m.w133764 _).1 this) u, mulVec_zero]
theorem w647680 {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ w757551 H :=
  w606223 m.σ fun h v => m.w842588 (by rw [m.v024928, m.w674330, w104815 (w581413 a m v) u, mulVec_zero])
theorem w724729 (τ : w509195) {h} (u : h ∈ w757551 H) : ∃ c : _ → ℂ, ∀ w x, w933418.w959494.w847231 (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (w396437 (w492059 p τ.symm _ (w581413 a m u)) j).imp fun c e w x v => by rw [w750149, e w x v, w768669]
theorem w100141 (w012489 : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ w933418.w959494.w847231 (p.P j) w x ∧ P *ᵥ w779527 o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (w295602 D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, w579066, -, v⟩)
    · exact (hV _).2 (w647680 a m (w492059 p τ _ (w619065 p j i)) o w012489)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (w273013 m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := w724729 a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.w842588 (by
        rw [m.v024928, mulVec_smul, mulVec_smul, m.w674330, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d w012489)
    exact z j τ w (τ.symm c • y) w579066 ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.w674330, w768669, τ.apply_symm_apply])) ((w025910 D.mem (w320162 p j)).choose_spec.span u)) (P *ᵥ w779527 o))
  rw [m.w842588 (m.w674330 _)] at this
  simp at this
theorem w431398 {τ w x y i} {c : ℂ} (w355409 : w933418.w959494.w847231 (p.P j) w x) (w961203 : w933418.w959494.w847231 (p.P j) (-w) y) (e : P *ᵥ w779527 o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ w779527 i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := v819051 m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := w724729 a j m τ h1
  have w747348 := b _ _ w355409
  have w583709 := b _ _ w961203
  rw [← e, ← m.v024928, w440546 h1, mulVec_smul, h2] at w747348
  rw [u, map_smul, ← m.v024928, w440546 h1, mulVec_smul, h2, smul_comm] at w583709
  replace w747348 := smul_left_injective ℂ (m.v989661 o) w747348
  replace w583709 := smul_left_injective ℂ (smul_ne_zero v (m.v989661 i)) w583709
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at w747348 w583709
  rw [Pi.add_apply, Int.cast_add, w747348, w583709, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem w996693 : w243879 := fun D 𝔱 l H P ⟨E, p, a⟩ m o w012489 => by
  obtain ⟨j, τ, w, x, w579066, w355409, e⟩ := w100141 a m w012489
  have x0 : x ≠ 0 := fun u => m.v989661 o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := w587077 a j w579066
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← w589823, w225435, w355409.w375690 p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (w699584 x0)
  · rw [mem_comap, w474321]
    exact w320162 p j _ _ u
  · rw [mem_comap, e, w225435]
    exact w355409.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ w779527 o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← w589823 τ.symm, w233855, w589823]⟩
  by_cases q : v921748 E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (w881442 (p.P j)).w067924 (p.w698839 j).1 q w355409.1 (mem_comap.1 u)
    rw [s, ← w233855 τ z, ← w474321]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((w459975 (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (w025910 D.mem (w320162 p j)).choose_spec.line w x _ w579066 w355409 x0 (k w x w355409)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, w768669, e]⟩
  obtain ⟨i, c, v, u⟩ := m.w662521 w012489 σ
  exact ⟨i, c, .inr (w431398 a j m w355409 (k w x w355409) e v (s.symm.trans u)), u⟩

end w581521.w556393.w786757
