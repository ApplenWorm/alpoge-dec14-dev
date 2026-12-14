import P.M82994
import P.M28334
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w209072 {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, w155687 A) {w : v460876 (g + r) ℚ} (hw : w ∈ 𝔥) (w247127 : w642604 (-1) w)
    (w187560 : w769232 w = 0) {y : v460876 (g + r) ℂ} (w223984 : w642604 0 y) (y2 : w769232 y ∈ w821985 ℂ (𝔥.toSubmodule.map (w305029 ℚ)))
    (k : y * w292559 ℂ w - w292559 ℂ w * y ∈ w228282.v015092 𝔥) : y ∈ w228282.v015092 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (w228282.v015092 𝔥).map (w305029 ℂ) :=
    w983115 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, w382815 hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := w109350 hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (w382815 hw))
  have := w619282 hw w247127 w187560 (y := y - (A' + e • w292559 ℂ w)) (by simpa using w223984.v121055 (he.add ((w247127.w292559 (K := ℂ)).smul e)))
    (by rw [w392626, w558366, w234853, show w769232 A' = w769232 y from a2, show w769232 (w292559 ℂ w) = w292559 ℂ (w769232 w) from rfl, w187560,
      w884746, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (w267521 (fun _ a _ b => w922871 a b) _ a3 _ (w382815 hw)) using 1
      generalize A' + e • w292559 ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def w196953.w906864 (F : w196953) (g r : ℕ) : v460876 g ℚ × w228282.w772616 g r ℚ × w599178 r ℚ →ₗ[ℚ] v460876 (g + r) ℚ :=
  ⟨⟨fun p => v602622 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.w244611 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : v602622 0 0 (0 : w228282.w772616 g r ℚ) 0 = 0 := by simpa using (F.w244611 (-1) 0 0 (0 : w228282.w772616 g r ℚ) 0 0 0).symm
      simpa [z0] using (F.w244611 t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem w196953.mk_iff (F : w196953) {𝔨 : Lie g} {B : Submodule ℚ (w228282.w772616 g r ℚ)} {L} (w881442 : w279396 𝔨 B L) (A) :
    A ∈ w228282.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = v602622 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ w881442).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem w428124 (F : w196953) (w285968 : w129794) : w580425.w873694 := fun g r T 𝔨 B L w881442 w831843 hL hB hw T' hT' => by
  have h := w831843.1
  have pm := (F.w958473 h).2.1
  obtain ⟨w, w579066, w247127, w187560, v, e⟩ := F.w622517 h
  have w851052 : ∀ A ∈ w228282.mk false 𝔨 B L, A * w - w * A ∈ w228282.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (w960584.1 ((F.w842896 h w831843.2.1).1 w831843 w579066) A hA)
  let K := (w228282.v804134 T).toSubmodule.comap (F.w906864 g r)
  have w456038 : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := w249103 (fun A => A ∈ v477196 g r ∧ ∃ m ∈ w228282.v804134 T, A - m ∈ v482476 g (w941953 r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨w922871 a a', _, w922871 b b', by
        convert sub_mem (F.w882443 (w294847.2 a) c') (F.w882443 (pm m' b') c) using 1
        noncomm_ring⟩
    have : w240665 (w941953 r) T ≤ D := sup_le (fun A hA => ⟨w294847.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨w294847.1 ((F.w676723 h w318180).2.1 A ((le_sup_right : v482476 g _ ≤ w240665 _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, w066881⟩ := this (hB b hb)
    obtain ⟨S, -, w894543⟩ := ((F.m1 g r).2.2.1 _ _).1 w066881
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : v460876 g ℚ × w228282.w772616 g r ℚ × w599178 r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change v602622 0 0 b 0 - v602622 0 0 0 S ∈ _
    rwa [← w894543, sub_sub_cancel]
  have w475049 : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := w456038 b hb
      obtain ⟨S', s'⟩ := w456038 b' hb'
      have : v602622 0 0 b S * v602622 0 0 b' S' - v602622 0 0 b' S' * v602622 0 0 b S ∈ w228282.v804134 T := w922871 s s'
      rw [F.w474558 _ _ _ _ _ _ w770359 w770359] at this
      change v602622 0 0 0 (w601501 b b') ∈ w228282.v804134 T
      simpa using this) (hL hS)
  have w303567 : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := w456038 b hb
    have s2 : (0, b, w601501 b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ w228282.v804134 T) (e b S)).mp (w922871 s w579066)
    obtain ⟨_, -, _, -, S', w624511, w886459⟩ := (F.mk_iff w881442 _).1 (w851052 _ ((F.mk_iff w881442 _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at w886459
    convert add_mem (sub_mem (add_mem s s) s2) (w475049 _ w624511) using 1
    rw [← (F.w108492 w886459).2.2]; simp [two_smul]
  have w838305 : w769232 (w779923 T' - w779923 T) = v708981 (w040329 (v918804 T') - w040329 (v918804 T)) := by rw [w392626, w199307, F.w719554 h, F.w719554 hT'.1]
  refine ⟨hT'.1, w209072 pm w579066 w247127 w187560 (by simpa using (F.w945403 hT'.1).v121055 (F.w945403 h)) ?_
    (w983115 (U := (w228282.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (w292559 ℂ w) - LinearMap.mulLeft ℂ (w292559 ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := w249103 (· ∈ (w228282.v804134 T).toSubmodule.map (w305029 ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := w294847.1 (pm A a)
        obtain ⟨_, p'⟩ := w294847.1 (pm A' a')
        exact ⟨_, w922871 a a', (w392626 _ _).trans (by rw [w987482 p p', w987482 p' p]; rfl)⟩)
    have : w810138.v804134 (v918804 T) ≤ I := ((w285968 g).2.2.2.2 _ h.2).2 I ((w085446 (U := I.toSubmodule)).1
      (F.w719554 h ▸ w713244.2 fun l => ⟨_, w971400.1 (F.w958473 h).2.2 l, rfl⟩))
    rw [w838305]
    refine (w085446 (U := I.toSubmodule)).2 (w627527 this (hw ⟨hT'.1.2, w966932 (w121806 (w431854 := w066048 r 𝔨) (fun A hA =>
      ⟨w294847.1 (w831843.2.1 A hA), ?_⟩) hT'.2) w838305⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff w881442 _).1 hA
    rwa [F.w913491]
  · change w292559 ℂ A * w292559 ℂ w - w292559 ℂ w * w292559 ℂ A ∈ _
    rw [← w838420, ← w838420, ← w230349]
    obtain ⟨_, p⟩ := w294847.1 (w831843.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff w881442 _).1 (w851052 A hA)
    have := congrArg w769232 s
    rw [F.w913491, w392626, w987482 p w247127, w987482 w247127 p, w187560, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (w303567 b hb) (w475049 S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact w382815 k

def w748053 (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : w300491 (g + r)) : Prop := w228282.w496948 𝔫 T ∧ w228282.v460018 𝔫 T ⊆ w228282.v460018 (w240665 𝔲 T) T ∧
  ¬ w228282.v460018 𝔫 T ⊆ w228282.v460018 (v482476 g 𝔲) T
theorem w196953.w927897 (F : w196953) {𝔲 : Sub r} {α : v460876 (g + r) ℚ} (p : v879467 α) {𝔫 w557982 : Lie (g + r)} (c : w810138.w773707 α 𝔫 w557982) {T}
    (h : w748053 𝔲 𝔫 T) : w748053 𝔲 w557982 (w913766 α T) := by
  obtain ⟨a1, a2, a3, w560602⟩ := F.w399601 g r α p
  have m := h.1.1
  refine ⟨((w560602 _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((w560602 _ _ c).2.2 T m).2.2.1, ← ((w560602 _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((w560602 _ _ c).2.2 T m).2.2.1, ← ((w560602 _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ w982834 g r, w913766 α⁻¹ (w913766 α z) = z := fun z hz => by
      rw [← ((F.w258653 g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.w079641 _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem w652222 {G : ℕ} {α : v460876 G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, w810138.w773707 α a b :=
  ⟨w249103 (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert w922871 h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def w378386 (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem w378386.up {A : Matrix m n ℚ} (h : w378386 a A) (k : a ≤ b) : w378386 b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem w378386.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : w378386 (P ^ a) A)
    (k : w378386 (P ^ b) B) : w378386 (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, w747348, rfl⟩ := k
  refine ⟨A * B, w507898.1 (w006661 (w267958 (w507898.2 a1) (w507898.2 w747348)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem w378386.v121055 {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : w378386 (P ^ a) A) (k : w378386 (P ^ a) B) : w378386 (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, w747348, rfl⟩ := k
  refine ⟨A - B, w507898.1 (w006661 (w083196 (w507898.2 a1) (w507898.2 w747348)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem w378386.v480196 {A : Matrix m n ℚ} (h : w378386 a A) : w378386 a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem w378386.v159054 {A : Matrix m n ℚ} (h : w378386 a A) : w378386 a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem w378386.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : w378386 (P ^ a) A) : w378386 (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem w416803 : w378386 a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem w863697 : w378386 (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem w378386.w601501 {p q : w228282.w772616 g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (w613553 g) ≤ P) (h : w378386 (P ^ a) p) (k : w378386 (P ^ a) q) :
    w378386 (P ^ (a + 0 + 1 + a + 1 + 1)) (w601501 p q) := ((k.v159054.mul hn w863697).mul hn h).v121055 hP ((h.v159054.mul hn w863697).mul hn k)
theorem w378386.v602622 {x : v460876 g ℚ} {v : w228282.w772616 g r ℚ} {S : w599178 r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (w613553 g) ≤ P) (h1 : w378386 (P ^ a) x)
    (h2 : w378386 (P ^ a) v) (h3 : w378386 (P ^ a) S) : w378386 (P ^ (a + 0 + 1)) (v602622 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, w617143, w020316⟩ := (h2.v159054.mul hn w863697).v480196
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [w228282.v602622, ← w020316, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (w694113 g r) (w694113 g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
    obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, w617143]
  · ext i j
    obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
    obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [w683382]
end

end w228282.w642562.G
