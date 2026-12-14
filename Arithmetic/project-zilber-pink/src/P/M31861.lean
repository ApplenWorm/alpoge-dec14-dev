module

public import P.M95857

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w980889)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w866709 w099624)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.w964890
export _root_.w357961.w080701.w964890 (mono)
end w357961.w534253.w357961.w080701.w964890
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w280000 w291415)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w151609

theorem w862020 (g : w234091 p j) (i : ℕ) :
    w205776 (w687699 _ w509575 g)⁻¹ (w864189 (v099498 g i)) = v724479 (p ^ (j + 1)) (w509575 i) := by
  have h := w063112.w099624 (w687699 (p ^ (j + 1)) w509575 g)⁻¹ (w864189 (v663444 i : w617383 p j))
  rw [inv_inv, w257700 w509575 w176721] at h
  exact h.trans (w037283 w509575 i)

theorem w358161 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) := w703576.w142250 g i

theorem w528607 {g : w234091 p j} {i : ℕ} {y : W.M.F} (hy : v050344 (w864189 (v099498 g i)) y) :
    (w636091 w509575 g i).w662836 y := by
  have h := hy.smul (w687699 (p ^ (j + 1)) w509575 g)⁻¹
  rw [w862020] at h
  exact h.w658189 (I := {v558972 (p ^ (j + 1)) (w509575 i)}) fun x y e => by
    simp only [v724479]; rw [e _ (by simp)]

theorem w837591 {q i : ℕ} {s : Finset ℕ} :
    v558972 q (w509575 i) ∈ s.image (fun l => v558972 q (w509575 l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← w509575.injective (congrArg Prod.snd e : w509575 l = w509575 i)]

theorem w825548 {q n i : ℕ} : v558972 q (w509575 i) ∈ w490805 q w509575 n ↔ i < n := by
  rw [w490805, w837591, Finset.mem_range]

theorem w644083 {g : w234091 p j} {i n : ℕ} (hg : w666990.w231743 g n) (hi : i < n) {y : W.M.F}
    (hy : (w636091 w509575 g i).w662836 y) : w964890 (w490805 (p ^ (j + 1)) w509575 n) y := by
  have h := (w964890.mono hy (Finset.singleton_subset_iff.2 (w825548.2 hi))).renaming
    (w480470 w509575 w176721 hg)
  simpa only [w636091, smul_inv_smul] using h

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  w063112.w866709 I

variable [W.IsDense]

private theorem w621364 {q l : ℕ} (hq : 2 ≤ q) {ω ω' : w131897} (h : v724479 q l ω = v724479 q l ω') :
    ω (v558972 q l) = ω' (v558972 q l) := by
  have hs : w855532.size (v558972 q l) = q := by simp [v558972, w855532.size]; omega
  have := congrArg ZMod.val h
  simp only [v724479] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem w840217 {g : w234091 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : v050344 (fun ω α => w864189 (v099498 g (ι α)) ω) y) : (w636091 w509575 g i).w932892 W y := by
  classical
  refine ((hy.smul (w687699 (p ^ (j + 1)) w509575 g)⁻¹).w658189
    (I := Finset.univ.image fun α => v558972 (p ^ (j + 1)) (w509575 (ι α)))
    fun x x' e => funext fun α => ?_).v187697
    (Finset.disjoint_singleton_left.2 ?_)
  · show w205776 _ (w864189 (v099498 g (ι α))) x = w205776 _ (w864189 (v099498 g (ι α))) x'
    rw [w862020]; simp only [v724479]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (w509575.injective (congrArg Prod.snd e))

theorem w152761 {g : w234091 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : v050344 (w864189 (v099498 g l)) y) :
    (w636091 w509575 g i).w932892 W y :=
  w840217 (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem w630669 {g : w234091 p j} {i : ℕ} (hg : ∀ l < i, v099498 g l = v663444 l) {y : W.M.F}
    (hy : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 i)) y) : (w636091 w509575 g i).w932892 W y := by
  refine w840217 (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, w037283 w509575 l] at this
  exact w621364 w176721 this

theorem w083884 {g : w234091 p j} {i n : ℕ} (hg : w666990.w231743 g n) (hi : i < n) {I : Finset v642603}
    (hI : Disjoint (w490805 (p ^ (j + 1)) w509575 n) I) {y : W.M.F} (hy : w964890 I y) :
    (w636091 w509575 g i).w932892 W y := by
  have e : (w687699 (p ^ (j + 1)) w509575 g)⁻¹ • y = y := hy _ _ (w480470 w509575 w176721 hg).v308409 hI.symm
  show w117804 W {v558972 _ _} ((w687699 _ w509575 g)⁻¹ • y)
  rw [e]
  exact hy.v187697 (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (w825548.2 hi)))

theorem w725068 {B : w036615} {x y u : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y)
    (hu : B.w932892 W u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  have hK : w848504 (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, w903466.v720974 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (w224828 a b x).symm⟩⟩
  have := (w280000 hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [w126598]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (w607628 B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, w903466.v720974 x⟩ hy hu).2.1
  rwa [w305512, w087532, zero_add] at this

theorem w079459 (g : w234091 p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, w521195 (x l) ∧ v050344 (w864189 (v099498 g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, w209780, hx', -⟩ := w525773 (σ := s) (Z := fun α => w864189 (v099498 g α))
    (w834876.1 (w407738 g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, w209780, fun l hl => hx' ⟨l, hl⟩⟩

theorem w158449 (g : w234091 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, w521195 (x l) ∧ v050344 (w864189 (v099498 g l)) (x l)) : w381257 s x = x i ⊞₂ w381257 (s.erase i) x := by
  classical
  obtain ⟨𝒦, w209780, hK⟩ := w079459 g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact w665105 w209780 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem w660159 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    w381257 s x = w381257 s y := w703576.w660159 e

theorem w040060 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
    {φ : w042895 p} (hφ : w736061 p φ) {n : ℕ} (hn : w910661 p n φ) :
    ∃ I, Disjoint (w490805 (p ^ (j + 1)) w509575 n) I ∧ w964890 I (w096572 D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := w703576.w297253 (j := j) hφ
  refine ⟨t.image fun i => v558972 (p ^ (j + 1)) (w509575 i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (w231025 h hG hφ).2 t fun m hm => not_not.1 fun w713276 => hm ((ht m).2 w713276)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (w837591.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)

include h hG

theorem w907751 : w762319 (G.up (j + 1)) := (w767388.w649889 h hG (Nat.le_succ j)).1

theorem w891702 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w521195 (G.up (j + 1) (w864189 a)) ∧ v050344 (w864189 a) (G.up (j + 1) (w864189 a)) :=
  ⟨(w907751 h hG).w252960 _ (w501424 ha),
    fun g hg => ((w907751 h hG).eqv g _ (w501424 ha)).trans (by rw [hg])⟩

theorem w008073 {a : w617383 p j} (ha : w135277 a ≠ 0) : w521195 (w419586 G (w864189 a)) ∧ v050344 (w864189 a) (w419586 G (w864189 a)) :=
  have d := w703576.w884610 h hG (w501424 ha); ⟨d.w252960, d.fix⟩

theorem w441248 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w521195 (w686899 D η l j (w864189 a)) ∧ v050344 (w864189 a) (w686899 D η l j (w864189 a)) :=
  w703576.w789232 h hG (w501424 ha)

theorem w170332 {a : w617383 p j} (ha : w135277 a ≠ 0) : w225675 (G.up (j + 1) (w864189 a)) ^ 2 = j * v489123 η :=
  w767388.w803044 h hG ((w501424 ha).comp (w884073 (Nat.le_succ j)))

theorem w036544 (g : w234091 p j) (i : ℕ) (s : Finset ℕ) : (w636091 w509575 g i).w932892 W (w151294 G g (s.erase i)) :=
  (w036615.w980889 _).1.w381257 fun l hl =>
    w152761 (Finset.ne_of_mem_erase hl) (w891702 h hG (w479567 g l)).2

theorem w383206 (g : w234091 p j) (i : ℕ) : ∀ᶠ n in atTop,
    w071100 G n = G.up (j + 1) (w864189 (v099498 g i)) ⊞₂ w151294 G g ((Finset.range n).erase i) := by
  filter_upwards [w694488 h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, w151294, w151294, w158449 g (Finset.mem_range.2 hi) fun l => w891702 h hG (w479567 g l)]

theorem w872279 (g : w234091 p j) (i : ℕ) :
    ∀ᶠ n in atTop, w332852 G (Submodule.span (ZMod p) {w135277 (v099498 g i)}) n =
      w419586 G (w864189 (v099498 g i)) ⊞₂ w151294 G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [w666990.w902114 g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [w573309 h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, w251783,
    w158449 g hi' fun l => by
      split_ifs
      exacts [w008073 h hG (w479567 g l), w891702 h hG (w479567 g l)], w151294]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (w660159 fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem w617455 {g : w234091 p j} {i : ℕ} {u : W.M.F} (hu : (w636091 w509575 g i).w932892 W u) : ∀ᶠ n in atTop,
    w530770 (w332852 G (Submodule.span (ZMod p) {w135277 (v099498 g i)}) n) u = w530770 (w071100 G n) u ∧
    w530770 (w151294 G g ((Finset.range n).erase i)) u = w530770 (w071100 G n) u := by
  filter_upwards [w383206 h hG g i, w872279 h hG g i] with n hV hz
  have hr := w036544 h hG g i (Finset.range n)
  have hG' := w891702 h hG (w479567 g i)
  have hf := w008073 h hG (w479567 g i)
  rw [hz, hV, w725068 hG'.1 (w528607 hG'.2) hr hu, w725068 hf.1 (w528607 hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem w789097 {a : w617383 p j} (ha : w135277 a ≠ 0) {x : w583508 W (j + 1)} (hx : Eqv x) (hle : Le x (w851296 W))
    (hip : ∀ L, w369767 L → w530770 (x L) (G.up (j + 1) L) = j * v489123 η) :
    ∀ᶠ n in atTop, w530770 (w071100 G n) (x (w864189 a)) = j * v489123 η := by
  obtain ⟨g, rfl⟩ := w080288 ha
  have hU := w800500 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, w413497 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem w165904 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    ∀ᶠ n in atTop, w530770 (w071100 G n) (w419586 G (w864189 a)) = j * v489123 η :=
  w789097 h hG ha (w767388.w628497 h hG).eqv (w767388.w310133 h hG) fun _ hL => (w767388.w351929 h hG hL).1

theorem w049705 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    ∀ᶠ n in atTop, w530770 (w071100 G n) (w851296 W (w864189 a)) = j * v489123 η :=
  w789097 h hG ha w401404 w291415 (w767388.w649889 h hG (Nat.le_succ j)).2.2.2.2.1

theorem w615506 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    ∀ᶠ n in atTop, w530770 (w071100 G n) (G.up (j + 1) (w864189 a)) = j * v489123 η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← w710765 h hG (d := n)]
  exact w145789 h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem w810805 (n : ℕ) : w530770 (w071100 G n) (w071100 G n) = n * (j * v489123 η) := by
  have := (w945061 h hG (w053045 := ⊥) (w815867 := ⊥) (d := n) bot_le bot_le).1
  rwa [w710765 h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem w110241 {w053045 : Submodule (ZMod p) (v954643 p)} {n : ℕ} (hB : w053045 ≤ w691908 p n) :
    w530770 (w071100 G n) (w332852 G w053045 n) = n * (j * v489123 η) := by
  have := (w945061 h hG (w053045 := ⊥) (w815867 := w053045) bot_le hB).1
  rwa [w710765 h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem w210678 {d : v954643 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ w691908 p n) :
    w225675 (w332852 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * v489123 η) + Real.log p := by
  have e := (w945061 h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, w206583]

theorem w495519 (d : v954643 p) : w668408 (w071100 G) (w332852 G (Submodule.span (ZMod p) {d})) := by
  refine w305012 h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end w151609

end w357961.w534253.w357961.w080701
