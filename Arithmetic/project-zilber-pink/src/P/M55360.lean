import P.M96101

set_option autoImplicit false
noncomputable section
namespace w228282.w919769
open Matrix Complex w810138 w228282.w556393 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L : Sub r} {T T' : w300491 (g + r)}
variable (l1 : v804937) (m1 : w819929) (w258653 : w781981) (hT : T ∈ w982834 g r)
include l1 m1 w258653 hT

theorem w796677 (w180261 : w438664) (hd : w161820 𝔩 𝔥 B L) (hn : w496948 𝔩 T) :
    2 * w457948 𝔩 T = 2 * w810138.w457948 𝔥 (v918804 T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := w982718 l1 m1 w258653 hT hd hn
  have ge := w134181 (w258653 g r T hT).1
  obtain ⟨w367541, w569757, -⟩ := (l1 g).1 (v918804 T) hT.2
  have w464246 : ∀ a, a ∈ v034485 (v918804 T) ↔ w040329 (v918804 T) * a + a * w040329 (v918804 T) = 0 := fun a => .rfl
  have w507944 : ∀ a, w040329 (v918804 T) * a - a * w040329 (v918804 T) ∈ v034485 (v918804 T) := fun a => (w464246 _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, w367541, mul_assoc a, w367541]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(w398963 𝔥 ⊓ v034485 (v918804 T)) × w821985 ℝ B × w821985 ℂ L) →ₗ[ℝ] w300491 (g + r),
      ∀ x, Φ x = w358629 T (v602622 0 (v708981 x.1.1) (v708981 x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => w358629 T (v602622 0 (v708981 x.1.1) (v708981 x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, w659188 _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [v708981]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, w651891 _ _ _ _ _ m1, mul_zero]
      refine congrArg (w358629 T) ?_
      congr 1 <;> ext <;> simp [v708981]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have w537118 := w778110 h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := w798495 l1 m1 w258653 hT 0 w537118 (v708981 b) S
      obtain ⟨X', Y', w694113⟩ := w798495 l1 m1 w258653 hT 0 (w133299 w569757 w537118) X Y
      rw [e2, w694113, w651891 _ _ _ _ _ m1, w108492 _ _ _ _ _ _ _ _ m1] at e1
      have w033666 : w040329 (v918804 T) * a - a * w040329 (v918804 T) = 0 := by
        ext i j
        simpa [v708981, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have w574061 : (2 : ℝ) • (w040329 (v918804 T) * (w040329 (v918804 T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (w040329 (v918804 T)), ← (w464246 a).1 a2, ← sub_eq_zero.1 w033666]
      simpa [← mul_assoc, w367541] using w574061
    have k : ∀ (b : w772616 g r ℂ) (S : w599178 r ℂ), ⁅w779923 T, v602622 0 0 b S⁆ = v602622 0 0 (v708981 (w040329 (v918804 T)) * b - I • b)
        (w601501 (I • v708981 (w340883 T) - v708981 (w040329 (v918804 T) * w340883 T)) b - (2 * I) • S) := fun b S => by
      rw [(w258653 g r T hT).2.2.1, w474558 _ _ _ _ _ _ m1 (a := v708981 _) (w666946 ofRealHom w569757) w770359]; simp
    simp only [w096264, k, w651891 _ _ _ _ _ m1, w108492 _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← w203413, ← w203413, ← Matrix.mul_assoc, w367541] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [v708981] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [w096264, Matrix.mul_zero, smul_zero, sub_zero, w580215, zero_sub] at e2
      ext i j
      have w694113 : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * w694113 + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ w398963 𝔥, a ∈ v034485 (v918804 T) → ∀ b ∈ w821985 ℝ B, ∀ S ∈ w821985 ℂ L, w358629 T (v602622 0 (v708981 a) (v708981 b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : w772616 g r ℂ) (S : w599178 r ℂ), a ∈ v034485 (v918804 T) → v602622 0 (v708981 a) b S ∈ v015092 𝔩 → w358629 T (v602622 0 (v708981 a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.v337716.1 hm
      obtain ⟨w747348, w583709⟩ := w923417 hb
      convert sub_mem (p1 a a1 a2 _ w747348 S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.v879376 w583709) _
        (w741152.2 ⟨h.v996149 w583709, h.w723868 l1 hT w583709⟩)) using 1
      have e := (ge (v602622 0 (v708981 0) (v708981 (b.map im)) 0)).1
      rw [w357368 l1 m1 w258653 hT w770359, ← map_smul, w651891 _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [w979114 _ _ _ _ _ _ _ _ m1, w096264, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [v708981, Complex.ext_iff]
      ring
  have w510753 : LinearMap.range Φ = (w481299 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ w571453 (U := 𝔩.toSubmodule) (V := w481299 𝔩 T) (w358629 T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.v337716.2 ⟨x.1.2.1, w085446 x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅w779923 T, toC A⁆ ∈ v015092 𝔩 := hn.2.2 A hA
      have c2 : ⁅w779923 T, ⁅w779923 T, toC A⁆⁆ ∈ v015092 𝔩 := w571453 (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (w779923 T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅w779923 T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, w537118, -, eA⟩ := (w294847 m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, w694113⟩ := w798495 l1 m1 w258653 hT c (a := toR a) (w666946 (Rat.castHom ℝ) w537118) (v708981 (w343542 v)) (v708981 (w343542 S))
      obtain ⟨X', Y', w033666⟩ := w798495 l1 m1 w258653 hT 0 (w133299 w569757 (b := toR a) (w666946 (Rat.castHom ℝ) w537118)) X Y
      rw [← w703319, ← eA] at w694113
      rw [w694113] at c1 c2 e1 e2
      rw [w033666] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (w507944 _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (w507944 _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [w510753, finrank_prod, finrank_prod, f2 (w821985 ℂ L), w167994, w167994, ((w180261 g (v918804 T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (w481299 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem w750348 (w285968 : w129794) (w180261 : w438664) (w066881 : w867821) (w743280 : w008834) (w399601 : w573018) : w537219 := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (w743280 g r).2.2 T hT
  have w364845 : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, w155687 A) → v599993 g r ∈ 𝔩.normalizer → w161820 𝔩 (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) ∧
      w279396 (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) ∧ mk false (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) ≤ 𝔩 ∧
      (v599993 g r ∈ 𝔩 → 𝔩 = mk true (v918797 𝔩) (v527400 𝔩) (v638756 𝔩)) := fun 𝔩 hp hw => by
    have hd : w161820 𝔩 (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) := fun a v S => ⟨fun h => (w582376 m1 hp hw h).imp_left (w058410 m1 hp).2,
      fun h => w635760 m1 ((w058410 m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : w522554 (v918797 𝔩) := fun a ha => (w240889 m1 (hp _ ((w058410 m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ v918797 𝔩) v (w573381 : v ∈ v527400 𝔩) v' (hv' : v' ∈ v527400 𝔩) => (hd _ _ _).1
      (w474558 _ _ _ _ _ _ m1 (sp a ha) w770359 ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, w573381, zero_mem _⟩) ((w993607 m1).1 hv'))
    have ht : w279396 (v918797 𝔩) (v527400 𝔩) (v638756 𝔩) := ⟨sp, fun S hS => (w240889 m1 (hp _ ((w746400 m1).1 hS))).2,
      fun a ha v w573381 => by simpa using (k a ha 0 (zero_mem _) v w573381).2.1,
      fun v w573381 v' hv' => by simpa using (k 0 (zero_mem _) v w573381 v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, w573381, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, w573381, hS⟩
    have sh : ∀ c a v S, v602622 c a v S ∈ 𝔩 ↔ v602622 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := v602622 c a v S) (𝔩.smul_mem c w)
      rw [v599993, w651891 _ _ _ _ _ m1, w979114 _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, w573381, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, w573381, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (w294847 m1).1 (hp A hA)
    obtain ⟨ha, w573381, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, w573381, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨w229576 m1 w258653 hT ht, w982718 l1 m1 w258653 hT (w649781 m1 _ ht).1, w436861 l1 m1 w258653 hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have w997924 : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, v602622 1 0 v S ∈ v804134 T := by
      have h := (w329353 (U := (v804134 T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(w258653 g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ v804134 T) (w728194 (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from w997924,
        show (v708981 (w040329 (v918804 T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (w240889 m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : w300491 (g + r), w240665 ⊥ T = v804134 T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, w315849 m1]
      exact zero_mem _
    have w391106 := (w399601 g r _ (w679962 w066881 (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at w391106
    refine ⟨-v, _, hs, ?_⟩
    convert (w391106 _).1 h using 1
    rw [w186896 w066881 (one_mem _) (-v) hs, v599993]
    clear * -
    simp [w968964, w419177, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := w364845 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := w982718 l1 m1 w258653 hT hd hn
    exact ⟨w436861 l1 m1 w258653 hT ht h, Set.ext fun T' => and_congr_right (w668602 l1 m1 w258653 hT hd ht h),
      w796677 l1 m1 w258653 hT w180261 hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := w364845 (v804134 T) ad.2.1 ((v804134 T).le_normalizer w)
    obtain ⟨a, b⟩ := (w229576 m1 w258653 hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (w285968 g).2.2.2.2 (v918804 T) hT.2
    have le := d _ a.2.2
    have ht' : w279396 (w810138.v804134 (v918804 T)) (v527400 (v804134 T)) (v638756 (v804134 T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((w649781 m1 _ ht').1 x 0 0).1 (least _ ((w229576 m1 w258653 hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end w228282.w919769
