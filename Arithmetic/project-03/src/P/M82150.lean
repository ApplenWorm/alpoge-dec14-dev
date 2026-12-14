import P.M57774
import P.M78776
import P.M65050

noncomputable section
namespace w439130.w611278.w960669
open w242173.K Matrix Complex w595962 w277889 w439130.V.w618655

namespace w423253

variable {g M : ℕ} {δ : Type}

structure v935882 (g M : ℕ) (δ : Type) where
  sub : v697191 g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  w033751 : ∀ j, phase j ^ (4 * M ^ 2) = 1

def v935882.w891620 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : v935882 g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ w667951 M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def v935882.v223920 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : v935882 g M δ) : Prop :=
  (∀ Ω, w421579 Ω → ∃ W, w421579 W ∧ t.w891620 Φ k Ω W) ∧ ∀ W, w421579 W → ∃ Ω, w421579 Ω ∧ t.w891620 Φ k Ω W

def v935882.v080867 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : v935882 g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def v935882.v419109 : v935882 g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def v935882.trans (r s : v935882 g M δ) : v935882 g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.w033751, s.sub.w033751, one_mul], fun χ h => s.sub.w537560 _ (r.sub.w537560 χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.w033751, s.w033751, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem v935882.w201595 (W : Matrix (Fin g) (Fin g) ℂ) :
    (v935882.v419109 : v935882 g M δ).sub.null W = w667951 M W :=
  funext fun _ => one_mul _

theorem v935882.w186579 (Ω : Matrix (Fin g) (Fin g) ℂ) : (v935882.v419109 : v935882 g M δ).w891620 Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [v935882.w201595, one_smul], fun j => by simp [v935882.v419109]⟩

theorem v935882.w064582 : (v935882.v419109 : v935882 g M δ).v223920 Φ k :=
  ⟨fun Ω w976298 => ⟨Ω, w976298, v935882.w186579 Ω⟩, fun Ω w976298 => ⟨Ω, w976298, v935882.w186579 Ω⟩⟩

theorem v935882.w891620.trans {r s : v935882 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.w891620 Φ k Ω W) (hs : s.w891620 Φ k W Z) : (r.trans s).w891620 Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, v697191.null, k₁, smul_eq_mul, Function.comp_apply, v935882.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [v935882.trans, Equiv.trans_apply]
    ring

theorem w722993 (hΦ : w574132 M Φ k) (T : v818345 (Fin g)) :
    ∃ t : v935882 g M δ, ∀ Ω W κ, w421579 Ω → w421579 W → T.w643928 Ω W κ → t.w891620 Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ w976298 hW hT => ⟨κ, hT.1, (h Ω W κ w976298 hW hT).1, (h Ω W κ w976298 hW hT).2⟩⟩

theorem w287786 (hΦ : w574132 M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω)
    (c : Relation.ReflTransGen w595962.v155653 Ω W) : ∃ t : v935882 g M δ, t.v223920 Φ k ∧ t.w891620 Φ k Ω W := by
  induction c with
  | refl => exact ⟨v935882.v419109, v935882.w064582, v935882.w186579 _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := w595962.v155653.w862070 st
    obtain ⟨s, hs⟩ := w722993 hΦ T
    have key (Z) (w512847 : w421579 Z) : s.w891620 Φ k Z (f Z) :=
      (hf Z w512847).2.2.elim fun κ hκ => hs _ _ κ w512847 (hf Z w512847).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, r₂.trans (key _ (w923339 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z w512847).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem v016495 {t t' : v935882 g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.w891620 Φ k Ω W)
    (ht' : t'.w891620 Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.v080867 Φ n W = c ^ (4 * k) • t'.v080867 Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [v935882.v080867, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem w089666 (hM : M ≠ 0) (s : v697191 g M) (b c : w529675 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖w855666 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.w033751 b) (by positivity), norm_eq_one_of_pow_eq_one (w864774 c) (by positivity)⟩

private theorem w921157 (hM : M ≠ 0) (s : v697191 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω)
    (b : w529675 (Fin g) M) : ‖s.null Ω b‖ = ‖w385834 Ω (v749107 (s.map b))‖ := by
  rw [v697191.null, w360781 h.1, norm_mul, norm_mul, (w089666 hM s b b).1,
    (w089666 hM s b _).2, one_mul, one_mul]

private theorem w454227 (hM : M ≠ 0) (b : w529675 (Fin g) M) : IsOfFinOrder (w855666 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, w864774 b⟩

private theorem w896610 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.w033751 b⟩

private theorem w455934 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem w839617 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    w787938 {ξ | w421579 (v348260 M ξ)} (2 * g + 2) fun ξ => s.null (v348260 M ξ) b :=
  (((w048753 g M (s.map b) none).v319878 (w454227 hM (s.map b))).v319878
    (w896610 hM s b)).congr fun ξ hξ => by
      rw [v697191.null, w360781 hξ.1, w722466 hξ.1, Option.elim_none, one_mul]

private theorem w202551 (hM : M ≠ 0) (s : v697191 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : w034953 (1 / (4 * (g + 1).factorial : ℕ)) (v348260 M ξ)) (b : w529675 (Fin g) M) :
    ‖s.null (v348260 M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.v458770 (by positivity)
  generalize v348260 M ξ = Ω at h k ⊢
  rw [w921157 hM _ k, ← w279448 k.1]
  exact (w351552 w669257 h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem w814037 (hM : M ≠ 0) (t : v935882 g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.w033751 j) (by positivity)

private theorem w076543 (hM : M ≠ 0) (t : v935882 g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.v080867 Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [v935882.v080867, norm_pow, norm_mul (t.phase j), w814037 hM, one_mul]

private theorem w037220 [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : w301791 M Φ n A) (t : v935882 g M δ)
    (j : δ) : w787938 {ξ | w421579 (v348260 M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.v080867 Φ n (v348260 M ξ) j :=
  ((hs.w148789 (t.perm j)).v319878
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.w033751 j⟩)).pow 4

private theorem w323271 [Fintype δ] (hM : M ≠ 0) (p : v935882 g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (w529675 (Fin g) M → w529675 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.w033751 b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.w033751 j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := v697191.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def w336478 (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem w578045 {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : w336478 g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.w016201 _ _)
  have w570428 : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.w397981 _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have w705567 := w570428 (x := 1) (by norm_num)
  have w370482 := w570428 (x := 2) (by norm_num)
  have w279337 := w570428 (x := 4) (by norm_num)
  have w013161 := w570428 (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.v904578 w370482 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.v707039 g2 w705567
  have w618418 : M ^ 2 ≤ G^[3] (g + M + A) := h.v049081 M2 w370482
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.v707039 A2 w705567
  have w029086 : A ^ 4 ≤ G^[3] (g + M + A) := h.v049081 A2 w279337
  have w646213 : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.v049081 (h.up M2 (by norm_num)) tg
  have w524152 : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.v904578 (h.up w279337 (by norm_num)) w618418
  have w648733 : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.v049081 g1 (h.up w370482 (by norm_num))
  have w593284 : 2 * g + 2 ≤ G^[4] (g + M + A) := h.v707039 tg (h.up w370482 (by norm_num))
  have w341874 : (g + 1).factorial ≤ G^[4] (g + M + A) := h.v435866 g1
  have w617383 : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.v049081 A1 (h.up A2 (by norm_num))
  have w961900 : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.v049081 w524152 (h.up A2 (by norm_num))
  have w902096 : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.v904578 w646213 w524152
  have w491145 : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.v049081 w902096 (h.up w646213 (by norm_num))
  have w240694 : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.v904578 (h.up w617383 (by norm_num)) w961900
  have T1 := h.v904578 w491145 w240694
  have w822690 : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.v707039 (h.up A2 (by norm_num)) w648733
  have w276988 : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.v904578 (h.up w279337 (by norm_num)) w822690
  have w427199 : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.v904578 (h.up w618418 (by norm_num)) w593284
  have w511031 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.v904578 (h.up w279337 (by norm_num)) w341874
  have w811975 : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.v904578 w427199 w511031
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.v904578 w511031 (h.up g2 (by norm_num))
  have w424436 : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.v049081 (h.up w013161 (by norm_num)) fg
  have s2 := h.v707039 T1 (h.up w646213 (by norm_num))
  have w624511 := h.v707039 s2 (h.up w648733 (by norm_num))
  have w886459 := h.v707039 w624511 (h.up w276988 (by norm_num))
  have w407511 := h.v707039 w886459 (h.up w593284 (by norm_num))
  have w215507 := h.v707039 w407511 (h.up w811975 (by norm_num))
  have w550863 := h.v707039 w215507 (h.up w424436 (by norm_num))
  have w228407 := h.v707039 w550863 (h.up w029086 (by norm_num))
  have w092168 := h.v707039 w228407 (h.up A2 (by norm_num))
  exact hG.le w092168 (by norm_num)

end w423253

open w423253 in
theorem w638143 : w423253 := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have hD := w578045 hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold w336478 at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := w323271 (g := g) (M := M) (δ := δ) hM (v935882.v223920 Φ k)
  let := Fintype.ofFinite {t : v935882 g M δ // t.v223920 Φ k}
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, v354052 Ω → w034953 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (w561484 g).w258963
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have w390969 : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have w438391 : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, w787938 {ξ | w421579 (v348260 M ξ)} B fun ξ => w759223 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((w787938.const IsOfFinOrder.one).congr fun ξ _ => by simp [w759223]).mono B.zero_le
  have w323988 : ∀ (t : v935882 g M δ) {ξ : Sym2 (Fin g) → ℂ},
      w034953 (1 / (4 * (g + 1).factorial : ℕ)) (v348260 M ξ) → ∀ j, ‖t.v080867 Φ n (v348260 M ξ) j‖ ≤ D :=
    fun t ξ h j => (w076543 hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.v458770 (by positivity)) h _) 4).trans w438391)
  let X : w056197 (Sym2 (Fin g)) (w935068 g M) Unit δ {t : v935882 g M δ // t.v223920 Φ k}
      (4 * k) 0 :=
    { domain := {ξ | w421579 (v348260 M ξ)}
      reduced := {ξ | v354052 (v348260 M ξ)}
      base := fun t ξ => t.1.sub.null (v348260 M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.v080867 Φ n (v348260 M ξ)
      denominator := 0
      size := fun ξ => w090844 (v348260 M ξ)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w102492 := fun t b => ⟨_, w839617 hM t.1.sub b⟩
      w158924 := fun _ _ => ⟨0, unit 0⟩
      w400264 := fun t j => ⟨_, (w037220 hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := v016495 h₃ k₃ n
        exact ⟨w005195, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨u, k₃, k₄⟩ := w287786 hΦ h₁ k₂
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := v016495 h₃ k₄ n
        exact ⟨⟨u, k₃⟩, w005195, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | w034953 (1 / (4 * (g + 1).factorial : ℕ)) (v348260 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => w034953.v458770 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift w669257 hB ht,
        fun t ξ hξ => ⟨fun a => (w202551 hM t.1.sub hξ a).trans w390969, fun _ => norm_one.trans_le one,
          w323988 t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := v354052.w801792 hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (w921157 hM _ (v354052.w499241 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, w118076 hM (w256963 g r), fun ξ hξ => hξ.1.w499241,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      w232633 := fun t ξ hξ u _ v hd _ => by
        refine w526190 hM (v354052.w752385 hξ hL (w587005 v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := w089666 hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * w855666 (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * w855666 (t.1.sub.map a))⁻¹
        simp only [v697191.null, w360781 (w587005 _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [w945310] using k }
  have c₂ : Fintype.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : v935882 g M δ // t.v223920 Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.v686540 D :=
    { card := ⟨(w455934 g).trans (by omega), by
        rw [show Fintype.card (w935068 g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (w839617 hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((w037220 hM hs t.1 j).mono (by have := w455934 g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift w669257 (le_trans (by omega) hB) ht
        exact ⟨w034953.v458770 (by positivity) k, fun s => ⟨fun a => (w202551 hM s.1.sub k a).trans w390969,
          fun _ => norm_one.trans_le one, w323988 s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨v935882.v419109, v935882.w064582⟩, fun Ω w976298 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (w921157 hM _ (v354052.w499241 hξ) _).trans_le (v354052.w233724 hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * w090844 (v348260 M ξ))) ≤ ‖t.1.v080867 Φ n (v348260 M ξ) (t.1.perm.symm j)‖
    rw [w076543 hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * w090844 (v348260 M ξ)))
        = (c * Real.exp (-(r * w090844 (v348260 M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (v348260 M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (v348260 M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := w615091 hM w976298.1
    exact ⟨ξ, w976298, v935882.w201595 _, funext fun j => by simp [X, v935882.v080867, v935882.v419109]⟩

end w439130.w611278.w960669
