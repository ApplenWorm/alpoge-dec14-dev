import P.M31695
import P.M16108

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma w128584 {G : ℕ} (A B : v460876 G ℚ) : w228282.toC (A * B) = w228282.toC A * w228282.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma w945738 {G : ℕ} (A B : v460876 G ℚ) : w228282.toC (A - B) = w228282.toC A - w228282.toC B := by ext i j; simp [w228282.toC]
lemma w551332 {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, w238469 A) {X : v460876 G ℂ} (hX : X ∈ v015092 𝔩) : w238469 X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [w238469]
  | add x y _ _ a b => unfold w238469 at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold w238469 at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : w326116)
include l
lemma w294847 {A : v460876 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : v460876 (g + r) ℚ | w155687 A} ↔ w155687 A := by
  obtain ⟨𝔭, h, -⟩ := (l.w556812 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma w088552 {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, w155687 A) (b : ∀ A ∈ 𝔨, w155687 A) : ∀ A ∈ 𝔩 ⊔ 𝔨, w155687 A := fun _ h =>
  (w294847 l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (w294847 l).2 (a A x)) fun A x => (w294847 l).2 (b A x)) h)
lemma w519241 {𝔲 : Sub r} (hu : w886607 𝔲) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : w228282.w668408 (w902915 𝔲 T) T ∧ w240665 𝔲 T ≤ w902915 𝔲 T :=
  have a := (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : w240665 𝔲 T ≤ w902915 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (w294847 l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (w294847 l).1 x.2, le⟩
lemma w791279 {𝔲 : Sub r} (hu : w886607 𝔲) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : w228282.v460018 (w902915 𝔲 T) T ⊆ w228282.v460018 (w240665 𝔲 T) T := by
  have a := (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := w519241 l hu hT
  refine ((l.w077218 g r _ T (b.w831843 l)).2.2.2.1 _ (a.w831843 l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : w779923 T * w073643 T = I • w073643 T := (((l.w751528 g r T hT).2.1 _).2 rfl).1
  have e : w805591 T = (w073643 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [w073643, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [w805591]
  have L : w805591 T * w779923 T = -(I • w805591 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (w551332 (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ v015092 (w240665 𝔲 T), w805591 T * (w228282.toC A * X - X * w228282.toC A) * w073643 T ∈ w481299 (w240665 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← w128584, ← w128584, ← w945738]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (w779923 T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma w798941 (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, w155687 A) : 𝔩 ≤ (v482476 g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, w066881, w894543, -⟩ := l.w057649 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (w066881 ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (w894543 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [w238469])]
  exact (w894543 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [w601501]⟩
lemma w765613 {𝔲 : Sub r} (hu : w886607 𝔲) {T : w300491 (g + r)} {𝔩 : Lie (g + r)} (h : w228282.w496948 𝔩 T)
    (s : w228282.v460018 𝔩 T ⊆ w228282.v460018 (w240665 𝔲 T) T) : w228282.w496948 (v482476 g 𝔲 ⊔ 𝔩) T ∧ w228282.v460018 (v482476 g 𝔲 ⊔ 𝔩) T ⊆ w228282.v460018 (w240665 𝔲 T) T ∧
      (¬ w228282.v460018 𝔩 T ⊆ w228282.v460018 (v482476 g 𝔲) T → Module.finrank ℚ 𝔲 < w228282.w457948 (v482476 g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.w556812 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.w077218 g r _ T h).2.2.2.1 _ (a.w831843 l)).1
  obtain ⟨n1, e1⟩ := ((l.w077218 g r _ T n).2.2.2.1 _ h).2.2.2.2 (w798941 l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.w077218 g r _ T n).2.2.2.1 _ i).2.2.2.2 (w798941 l 𝔲 i.2.1)
  have w694113 := w875499 l h (a.w831843 l) s
  have w033666 := w177861 (show v482476 g 𝔲 ⊔ 𝔩 ⊓ w240665 𝔲 T ≤ (v482476 g 𝔲 ⊔ 𝔩) ⊓ w240665 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have w574061 := w177861 (show v482476 g 𝔲 ⊓ (𝔩 ⊓ w240665 𝔲 T) ≤ v482476 g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.w077218 g r _ T n1).2.2.2.1 _ (a.w831843 l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.w077218 g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma w408916 {𝔲 : Sub r} (hu : w886607 𝔲) {p T : w300491 (g + r)} (hp : p ∈ w982834 g r) (h : T ∈ w228282.v460018 (v482476 g 𝔲) p) :
    w228282.v460018 (w240665 𝔲 T) T = w228282.v460018 (w240665 𝔲 p) p := by
  have a := (((l.w556812 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.w556812 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.w784722.1 (w208748 le_sup_right p h)
  have b' := b.w784722.1 (w208748 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : w240665 𝔲 T = w240665 𝔲 p := le_antisymm (sup_le (a'.w731507 l) le_sup_right) (sup_le (b'.w731507 l) le_sup_right)
  rw [e, a.w898133 a']
lemma w228110 (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, w155687 A) → w117227 𝔩 N → w117227 (v482476 g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : w467740 (g + r), w419489 γ → ∀ A ∈ v482476 g 𝔲, v886128 γ.1 * A * v886128 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.w051665 g r).1 ℚ).1 _).1 ((l.w051665 g r).2.2.1 γ hγ).1
    have := (((l.w051665 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [w238469])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← w231131, mul_inv_cancel, show v886128 (1 : w467740 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [w601501]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.w269173 g r).1 (v482476 g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have w962180 := w798941 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (v482476 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((v482476 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (w962180 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (w962180 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : v482476 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := v482476 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma w517979 {c c' : ℝ} {τ : w300491 g} (h : v354052 c τ) (hc : c' ≤ c) (c0 : 0 < c') : v354052 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem v663616 (q : w810138.w527224.w543337) (go : w101002) (lc : w110939) : w380013 := by
  have one : ∀ G, w143928 fun M => ∃ c 𝒯, w767388 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ w810138.w527224.w590911 U := fun G =>
    w143928.mono (w143928.v873474 (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (w517979 x e c0)⟩ }, h.low, h.w670872⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => w517979 y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (w517979 x e h.red.1)⟩, h.w670872⟩, hq⟩
  intro g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : w143928 (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end w228282.w642562
