module

public import P.M11185
import P.M24769

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def w617739 (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev w256928.v804236 {r : w879198 E E} (ρ : w256928 r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.v036057 ⟨0, 0⟩ (w617739 a.c e) a.h b

namespace w256928
variable {r : w879198 E E} (ρ : w256928 r)

private theorem w248654 (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.v804236 e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.w048140 _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem w025136 {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.v804236 e b a :=
  (ρ.w048140 _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem w455142 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.v804236 e b a :=
  ρ.w025136 fun _ _ => le_sup_right

private theorem w436486 (e : E) (b : ℝ) (a : Tag E) : ρ.v804236 e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.w248654 e b a le_rfl

private theorem w691944 (e : E) (b : ℝ) (a : Tag E) :
    ρ.v804236 e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.w248654 e b a zero_le_one

private theorem w017995 (e : E) (a : Tag E) : Antitone fun b => ρ.v804236 e b a :=
  fun _ _ hb => ρ.w281881 _ _ le_rfl hb

private theorem w071116 (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.v804236 e b a) (ρ.v804236 e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.v287395 (ρ.w436486 e b a) (ρ.w455142 e b' a))
  rw [ρ.M.w899563, ρ.w955926]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem w741103 (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem w308263 {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end w256928

namespace w461013
variable {r : w879198 E E} (h : w461013 r) (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem w995762 (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.w955926, h.v433296]

private theorem w668317 {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.w623087 l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [w924590.w623087, h.w995762 ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem w887681 (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.w623087 atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨w617739 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .w235040 fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = w617739 a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, w617739]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.w066721 ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.w741103] at hC
  have hK : ρ.M.w623087 atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨w617739 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .v558824 ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.w438100 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.v281426 hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem w934507 (e : E) (b : ℝ) (a : Tag E) : ρ.v804236 e b a ⊔ ρ.v804236 (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.w436486 _ _ _) (ρ.w436486 _ _ _))
    (sup_le (ρ.M.w190289 fun ε hε => ?_) (le_sup_of_le_left (ρ.w455142 _ _ _)))
  obtain ⟨Y, hY, w834269⟩ := ρ.w725949 ⟨0, 0⟩ (w617739 a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, w512847, w104701⟩ := ρ.w725949 ⟨0, 0⟩ (w617739 a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have w079372 := ((h.w887681 ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).v479243
    (h.w887681 ρ (-e) (-b) a hx fun y hy =>
      ⟨w512847 y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.w741103, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.w069329 ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.w473026 (ρ.M.w105734 w079372) _).trans ((ρ.M.w168318 _ _ _ _).trans ?_)
  exact (add_le_add w834269 w104701).trans_eq (ENNReal.add_halves ε)

private theorem w498191 (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.w623087 atTop (fun _ => ρ.v804236 e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.w623087 atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.w668317 ρ ?_
    have w745081 : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine w745081.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((w924590.w623087.v558824 (.of_forall hS)).v617940 hK).v479243 (.v558824 (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.w248654 e b a hy) (.of_forall fun _ => le_rfl)

private theorem w697780 (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.w623087 atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.v804236 e b (a i)) ⊓
      univ.sup fun k => ρ.v804236 (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.w623087 atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .v558824 (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.w308263 (s y) none)))
  have hP := h₀.v281426 (.w557168 (s := univ) fun i _ =>
    h.w498191 ρ e hm (a i) fun y => ρ.w308263 (s y) (some (.inl i)))
  have hQ := w924590.w623087.w557168 (s := univ) fun k _ =>
    h.w498191 ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.w308263 (s y) (some (.inr k))
  refine (hP.v467638 hQ).trans (.v558824 (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.w076802 ρ 0 (y • e) 0 (y * m) (s y)

theorem w010688 (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.v804236 e b (a i)) ⊓ (univ.sup fun k => ρ.v804236 (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.w105734 ((h.w697780 ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem w787443 (e : E) (b : ℝ) (a a' : Tag E) : ρ.v804236 e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.v804236 e b a' := by
  refine (ρ.w774388 h.w017790 _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.w190289 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, w573381, hε'⟩ :=
    ρ.M.w582005 (ρ.w017995 e a') hb₀ (ρ.w071116 e a' b₀ b) hε
  have hind : (ρ.v804236 e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.v804236 e v a') ⊓ ρ.v804236 (-e) (-u) a' ≤ ρ.v804236 e v a' := by
    have := h.w010688 ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.w017995 e a w573381)) _)).trans this).trans
      (ρ.w455142 _ _ _)
  refine (ρ.M.w895721 _ (ρ.w017995 e a' (hu.trans huv.le))).trans
    ((ρ.M.w823500 (inf_le_right.trans (h.w934507 ρ e u a').ge) (ρ.w017995 e a' huv.le)).trans ?_)
  rwa [ρ.M.w644840 hind, add_zero]

theorem w273772 (ξ η : E) (c a b : ℝ) :
    ρ.v804236 ξ a ⟨0, c⟩ ⊓ ρ.v804236 η b ⟨0, c⟩ ≤ ρ.v804236 (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.w025136 fun y hy => ?_
  calc ρ.v804236 ξ a ⟨0, c⟩ ⊓ ρ.v804236 η b ⟨0, c⟩
      ≤ ρ.v804236 η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.w248654 ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.v804236 η b ⟨0 + y • ξ, c - y * a⟩ := h.w787443 ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.w248654 η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem w756714 (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.v804236 e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, w573381, hε'⟩ := ρ.M.w582005 (ρ.w017995 e ⟨0, c⟩) hb
    (ρ.w071116 e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, w495259⟩ := exists_between huv
  have hind := h.w697780 ρ e w495259 hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.w438100 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (w495259.le.trans w573381) hy₀)⟩
  refine (ρ.M.v287395 (inf_le_inf_left _ hK) (ρ.w017995 e _ (hu.trans huv.le))).trans
    ((ρ.M.w823500 ((inf_le_left.trans le_sup_left).trans (h.w934507 ρ e u ⟨0, c⟩).ge)
      (ρ.w017995 e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.w895721 _ (ρ.w455142 _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem w951641 (e : E) (b c : ℝ) : ρ.M.rel (ρ.v804236 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.v804236 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have w469651 : ρ'.v036057 ⟨0, 0⟩ (w617739 0 e) 0 b = ρ.v804236 e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have w690108 := ρ.w048140 ⟨0, 0⟩ (w617739 0 e) c b
    simp only [hy] at w690108
    exact (ρ'.w048140 _ _ _ _).unique w690108
  have w441061 := w256928.w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [w270753, univ_eq_empty, sup_empty, bot_inf_eq, v747052.Sub.v985778, bot_sup_eq, v747052.Sub.w972527,
    w256928.w741103] at w441061
  have hrel := w256928.w003027.v557380 (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.w017790.col b a m c)) (ρ.w741517 ρ' ⟨0, 0⟩ (w617739 0 e) 0 b) w441061
  rw [w469651] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem w746584 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.v804236 e b ⟨e, c - δ⟩ ≤ ρ.v804236 e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.v804236 e b ⟨0, c + b⟩ := by
  have hcell : ρ.v804236 (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.v804236 e b ⟨e, c - δ⟩ ≤ ρ.v804236 e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.w787443 ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.w691944 (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.w017995 e _ (le_add_of_nonneg_right hδ)), h.w934507 ρ]
  exact le_inf (ρ.w436486 _ _ _) le_rfl

private theorem w236602 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.v804236 e b ⟨e, c - δ⟩ ≤ ρ.v804236 e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.v804236 e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.w746584 ρ e c _ δ hδ) _)

private theorem w731764 (e : E) (a : Tag E) :
    ρ.M.w623087 atTop (fun b : ℝ => ρ.v804236 e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.w623087 atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.w668317 ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.v281426 (.v558824 (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.w691944 e b a)
    (.of_forall fun _ => le_rfl)

private theorem w073265 (ξ : E) (c : ℝ) :
    ρ.M.w623087 (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .w848808 ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.w994005 ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have w081924 := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.w899563, ρ.M.w899563, h.w995762, h.w995762] at w081924
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, w081924, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.w473026 le_sup_left _

theorem w814277 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.v804236 e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have w534038 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, w456419, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.w073265 ρ e c) _ w534038).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.w731764 ρ (-e) ⟨e, c - δ⟩) _ w534038).exists
  have w494155 : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (w494155.eventually (ENNReal.tendsto_nhds_zero.1 (h.w731764 ρ e ⟨e, c - δ⟩) _ w534038)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.v804236 e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.v804236 e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.v804236 (-e) b ⟨e, c - δ⟩) := by
    rw [← h.w934507 ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.w236602 ρ e c (-b) δ (le_of_lt hδ) n) _
  have w237121 := (ρ.M.w168318 _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at w237121
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.w668624 _ _ _).trans (add_le_add w456419 ((ρ.M.w473026 hcover _).trans ?_))
        refine (ρ.M.w168318 _ _ _ _).trans ?_
        rwa [ρ.M.w616425, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end w461013
end w357961.v174784
