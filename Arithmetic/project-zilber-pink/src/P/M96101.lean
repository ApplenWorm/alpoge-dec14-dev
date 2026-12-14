import P.M12830

set_option autoImplicit false
noncomputable section
namespace w228282.w919769
open Matrix Complex w810138 w228282.w556393 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L : Sub r} {T T' : w300491 (g + r)}

def w161820 (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, v602622 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def w314287 (𝔥 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) (T : w300491 (g + r)) : Prop :=
  w810138.w496948 𝔥 (v918804 T) ∧ (∀ b ∈ B, w040329 (v918804 T) * w343542 b ∈ w821985 ℝ B ∧ w601501 (w340883 T) (w343542 b) ∈ w821985 ℝ L) ∧ ∀ a ∈ 𝔥, toR a * w340883 T ∈ w821985 ℝ B

theorem w161820.v337716 (h : w161820 𝔩 𝔥 B L) {a : v460876 g ℝ} {v : w772616 g r ℂ} {S : w599178 r ℂ} :
    v602622 0 (v708981 a) v S ∈ w228282.v015092 𝔩 ↔ a ∈ w398963 𝔥 ∧ v ∈ w821985 ℂ B ∧ S ∈ w821985 ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (w422927 (U := 𝔥.toSubmodule)))
  refine (w329353 (U := 𝔩.toSubmodule)).trans ?_
  simp only [w329353, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (v602622 0 (v708981 a) v S).map φ = _ from w728194 φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem w703319 (c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) :
    toC (v602622 c a v S) = v602622 (c : ℂ) (v708981 (toR a)) (v708981 (w343542 v)) (v708981 (w343542 S)) :=
  (w728194 (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, w343542, toR])

theorem w203413 {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : v708981 (x * y) = v708981 x * v708981 y :=
  Matrix.map_mul (f := ofRealHom)
theorem w199307 {m n : Type} (x y : Matrix m n ℝ) : v708981 (x - y) = v708981 x - v708981 y := by ext; simp [v708981]
theorem w096264 {m n : Type} : v708981 (0 : Matrix m n ℝ) = 0 := by ext; simp [v708981]
theorem w333529 {m n : Type} : w343542 (0 : Matrix m n ℚ) = 0 := by ext; simp [w343542]
theorem w472278 (v w : w772616 g r ℝ) : v708981 (w601501 v w) = w601501 (v708981 v) (v708981 w) := w448506 ofRealHom v w
theorem w706163 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : w343542 A ∈ w821985 ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem w257394 (h : w279396 𝔥 B L) {a : v460876 g ℝ} {v : w772616 g r ℝ} (ha : a ∈ w398963 𝔥) (w573381 : v ∈ w821985 ℝ B) : a * v ∈ w821985 ℝ B := by
  refine w571453 (U := 𝔥.toSubmodule) (V := w821985 ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine w571453 (V := w821985 ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) w573381
  exact (congrArg (· ∈ w821985 ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (w706163 (h.2.2.1 A hA b hb))
theorem w664533 (h : w279396 𝔥 B L) {v w : w772616 g r ℝ} (w573381 : v ∈ w821985 ℝ B) (hw : w ∈ w821985 ℝ B) : w601501 v w ∈ w821985 ℝ L := by
  refine w571453 (V := w821985 ℝ L) ((w176804 ℝ).flip w) (fun A hA => ?_) w573381
  refine w571453 (V := w821985 ℝ L) (w176804 ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ w821985 ℝ L) (w448506 (Rat.castHom ℝ) A b)).mp (w706163 (h.2.2.2 A hA b hb))
theorem w314287.v879376 (h : w314287 𝔥 B L T) {b : w772616 g r ℝ} (hb : b ∈ w821985 ℝ B) : w040329 (v918804 T) * b ∈ w821985 ℝ B :=
  w571453 (V := w821985 ℝ B) (mulLeftLinearMap _ ℝ (w040329 (v918804 T))) (fun b hb => (h.2.1 b hb).1) hb
theorem w314287.v996149 (h : w314287 𝔥 B L T) {b : w772616 g r ℝ} (hb : b ∈ w821985 ℝ B) : w601501 (w340883 T) b ∈ w821985 ℝ L :=
  w571453 (V := w821985 ℝ L) (w176804 ℝ (w340883 T)) (fun b hb => (h.2.1 b hb).2) hb
theorem w314287.v (h : w314287 𝔥 B L T) {a : v460876 g ℝ} (ha : a ∈ w398963 𝔥) : a * w340883 T ∈ w821985 ℝ B :=
  w571453 (U := 𝔥.toSubmodule) (V := w821985 ℝ B) (mulRightLinearMap _ ℝ (w340883 T)) h.2.2 ha
theorem w133299 {a b : v460876 g ℝ} (ha : w238469 a) (hb : w238469 b) : w238469 (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [w238469, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem w778110 (h : w522554 𝔥) {a : v460876 g ℝ} (ha : a ∈ w398963 𝔥) : w238469 a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact w666946 (Rat.castHom ℝ) (h A hA)
  | zero => exact w770359
  | add x y _ _ a b => rw [w238469, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : v804937) (m1 : w819929) (w258653 : w781981) (hT : T ∈ w982834 g r)
include m1 in
theorem w649781 (ε : Bool) (h : w279396 𝔥 B L) : w161820 (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, w155687 A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', w573381, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (w108492 _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, w573381, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (w294847 m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 w258653 hT
theorem w798495 (c : ℂ) {a : v460876 g ℝ} (ha : w238469 a) (b : w772616 g r ℂ) (S : w599178 r ℂ) :
    ∃ X Y, ⁅w779923 T, v602622 c (v708981 a) b S⁆ = v602622 0 (v708981 (w040329 (v918804 T) * a - a * w040329 (v918804 T))) X Y := by
  rw [w199307, w203413, w203413, (w258653 g r T hT).2.2.1]
  exact ⟨_, _, w474558 _ _ _ _ _ _ m1 (w666946 ofRealHom ((l1 g).1 (v918804 T) hT.2).2.1) (w666946 ofRealHom ha)⟩

theorem w357368 {a : v460876 g ℝ} (ha : w238469 a) (b : w772616 g r ℝ) (S : w599178 r ℂ) : ⁅w779923 T, v602622 0 (v708981 a) (v708981 b) S⁆ =
    v602622 0 (v708981 (w040329 (v918804 T) * a - a * w040329 (v918804 T)))
      (-(I • v708981 (a * w340883 T) - v708981 (a * (w040329 (v918804 T) * w340883 T))) - (I • v708981 b - v708981 (w040329 (v918804 T) * b)))
      (I • v708981 (w601501 (w340883 T) b) - v708981 (w601501 (w040329 (v918804 T) * w340883 T) b) - (2 * I) • S) := by
  rw [(w258653 g r T hT).2.2.1, w474558 _ _ _ _ _ _ m1 (a := v708981 _) (a' := v708981 a)
    (w666946 ofRealHom ((l1 g).1 (v918804 T) hT.2).2.1) (w666946 ofRealHom ha)]
  congr 1
  · rw [w199307, w203413, w203413]
  · simp only [w203413, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [w472278]
    simp [w968964]

theorem w982718 (hd : w161820 𝔩 𝔥 B L) (h : w496948 𝔩 T) : w314287 𝔥 B L T := by
  have sp : w522554 𝔥 := fun a ha => (w240889 m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.v337716.1 ((congrArg (· ∈ w228282.v015092 𝔩)
    (w357368 l1 m1 w258653 hT (a := toR a) (w666946 (Rat.castHom ℝ) (sp a ha)) (w343542 b) 0)).mp (by
      simpa only [w703319, Rat.cast_zero, w333529, w096264, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, w456038, w475049⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : v460876 g ℚ) = 0 from w333529, Matrix.zero_mul, w096264, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, w741152] at w456038 w475049
    exact ⟨w456038.2, w475049.1⟩
  · have w456038 := (k a ha 0 (zero_mem _)).2.1
    simp only [w333529, Matrix.mul_zero, w096264, smul_zero, sub_zero, neg_mem_iff, w741152] at w456038
    exact w456038.1

omit m1 w258653 in
theorem w314287.w723868 (h : w314287 𝔥 B L T) {b : w772616 g r ℝ} (hb : b ∈ w821985 ℝ B) : w228282.w601501 (w040329 (v918804 T) * w340883 T) b ∈ w821985 ℝ L := by
  rw [w242256 ((l1 g).1 (v918804 T) hT.2).2.1]
  exact neg_mem (h.v996149 (h.v879376 hb))

theorem w436861 (ht : w279396 𝔥 B L) (h : w314287 𝔥 B L T) : w496948 (mk false 𝔥 B L) T := by
  refine ⟨hT, (w649781 m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, w703319, Rat.cast_zero, ← Ring.lie_def, w357368 l1 m1 w258653 hT (a := toR a) (w666946 (Rat.castHom ℝ) (ht.1 a ha)),
    (w649781 m1 _ ht).1.v337716]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (w741152.2 ⟨h.2.2 a ha, ?_⟩)) (w741152.2 ⟨w706163 hb, (h.2.1 b hb).1⟩),
    sub_mem (w741152.2 ⟨(h.2.1 b hb).2, h.w723868 l1 hT (w706163 hb)⟩) (Submodule.smul_mem _ _ (w085446 (w706163 hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.v879376 (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem w229576 (ht : w279396 𝔥 B L) : w668408 (mk true 𝔥 B L) T ↔ w810138.w668408 𝔥 (v918804 T) ∧ w340883 T ∈ w821985 ℝ B ∧ w833695 T ∈ w821985 ℂ L := by
  have w : I • toC (v602622 1 0 (0 : w772616 g r ℚ) 0) ∈ v015092 (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have w399631 : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [w668408, ← Submodule.sub_mem_iff_left _ w, (w258653 g r T hT).2.2.1, w703319, w651891 _ _ _ _ _ m1, w979114 _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : v460876 g ℚ) = 0 from w333529, w333529, w096264, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (w649781 m1 _ ht).1.v337716, w741152]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ w399631).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (w085446 (w664533 ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := w257394 ht a.2.2 b
  exact ⟨hT, (w649781 m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (w085446 (w664533 ht b c)))⟩

theorem w668602 (hd : w161820 𝔩 𝔥 B L) (ht : w279396 𝔥 B L) (h : w314287 𝔥 B L T) (hT' : T' ∈ w982834 g r) : w779923 T' - w779923 T ∈ v015092 𝔩 ↔
    v918804 T' ∈ w810138.v460018 𝔥 (v918804 T) ∧ w340883 T' - w340883 T ∈ w821985 ℝ B ∧ w833695 T' - w833695 T ∈ w821985 ℂ L := by
  rw [(w258653 g r T hT).2.2.1, (w258653 g r T' hT').2.2.1, w979114 _ _ _ _ _ _ _ _ m1, sub_self, ← w199307, hd.v337716,
    sub_sub_sub_comm, ← smul_sub, ← w199307, ← w199307, w741152, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← w199307,
    show v918804 T' ∈ w810138.v460018 𝔥 (v918804 T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : w040329 (v918804 T') * w340883 T' - w040329 (v918804 T) * w340883 T ∈ w821985 ℝ B := by
    convert add_mem (add_mem (h.v a) (h.v879376 b)) (w257394 ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : w601501 (w340883 T') (w040329 (v918804 T') * w340883 T') - w601501 (w340883 T) (w040329 (v918804 T) * w340883 T) ∈ w821985 ℝ L := by
    convert add_mem (sub_mem (h.v996149 c) (h.w723868 l1 hT b)) (w664533 ht b c) using 1
    rw [w063415 (w040329 (v918804 T) * w340883 T)]
    simp only [w968964, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (w085446 d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end w228282.w919769
