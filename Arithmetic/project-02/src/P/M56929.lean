module

public import P.M95674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w703576
private def w259721 (D : v873289 W) (η l : ℝ) (G : w583508 W j) (g : w234091 p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (w381257 t (fun a => v749107 G (a ≠ i) (w864189 (v099498 g a))) ⊞₂ w381257 t fun a => w686899 D η l j (w864189 (v099498 1 a))) ⊞₂
    w457746 W (w773382 (p ^ (j + 1)) w509575 t)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) {g : w234091 p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem w521720 (hg : ∀ a, (v099498 g a).support ⊆ {a, i}) (hi : i ∈ t) :
    v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 t fun a => v749107 G (a ≠ i) (w864189 (v099498 g a))) ∧
      v050344 (w886509 (w773382 (p ^ (j + 1)) w509575 t)) (w381257 t fun a => w686899 D η l j (w864189 (v099498 1 a))) :=
  ⟨(w146366 h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (w363585 h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem w219624 (hg : ∀ a, (v099498 g a).support ⊆ {a, i}) (hi : i ∈ t) :
    w964890 (w773382 (p ^ (j + 1)) w509575 t) (w259721 D η l G g i t) :=
  have cone := (w070183 (X := W.M.F) (w773382 (p ^ (j + 1)) w509575 t)).1
  cone.box _ (cone.box _ ((w521720 h hG hg hi).1.w658189 (w866709 _)) _
    ((w521720 h hG hg hi).2.w658189 (w866709 _))) _ (w803737 (W := W) _ ▸ w924746.1 (w036615.w208856 _).2)
private theorem w527719 (hg : ∀ a, (v099498 g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : v099498 g a = v663444 a) : w259721 D η l G g i (insert a t) = w259721 D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := w521720 h hG hg hi
  have u : w369767 (w864189 (v663444 a : w617383 p j)) := w142250 1 a
  have w677027 := w884610 h hG u
  have flat : w517465 (insert a t) fun a => w686899 D η l j (w864189 (v099498 1 a)) :=
    w526740 (Z := fun a => w864189 (v099498 1 a)) (w618105 1 _) fun a _ => w789232 h hG (w142250 1 a)
  have top : w851296 W (w864189 (v663444 a : w617383 p j)) = w851296 W (w886509 (w773382 (p ^ (j + 1)) w509575 {a})) := by
    rw [w120432, w068635, w864189, w037283, ← (w583069 (v847862 p j) _).top, w983851]
  have names : w773382 (p ^ (j + 1)) w509575 (insert a t) = w773382 (p ^ (j + 1)) w509575 t ∪ w773382 (p ^ (j + 1)) w509575 {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have w123209 := (((w140289 _).1.box _ f₁ _ f₂).w658189 (w866709 _)).mono (names.ge.trans' Finset.subset_union_left)
  have w442274 := ((w866599 (W := W) ⟨_, w866709 _⟩).w658189 (w866709 _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [w259721, w259721, (w992815 h hG g _ (· ≠ i)).v354434 ha, flat.v354434 ha,
    w795465 G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show v099498 (1 : w234091 p j) a = v663444 a from rfl,
    (w986775 (w981815 ha) w677027.w252960 w677027.w350471 w677027.box w677027.fix w677027.fix' f₁ f₂).2.2, hG.w427619 h u, top,
    w661912 (w851296 W _), ← w249741 w123209 w442274, names, ← w841144 (w258113 (by simpa using ha))]
private theorem w958493 (hg : ∀ a, (v099498 g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, v099498 g a = v663444 a)
    {t' : Finset ℕ} (ht : t ⊆ t') : w259721 D η l G g i t' = w259721 D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [w527719 h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem w943770 {φ : w042895 p} (hφ : w736061 p φ) : ∃ (g : w234091 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ v099498 g i = v663444 i ∧ (∀ a, (v099498 g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → w135317 D η l G 1 φ d = w259721 D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := w297253 (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : w332852 G (LinearMap.ker φ ⊓ w691908 p d) d = w381257 (Finset.range d) fun a => v749107 G (a ≠ i) (w864189 (v099498 g a)) :=
    (w573309 h hG (ad d sub)).trans (w660159 fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := w521720 h hG supp (sub hi)
  rw [← w958493 h hG supp hi off sub, w135317, z, w100423, w259721]
  exact w249741 (f₁.w658189 (w866709 _)) (f₂.w658189 (w866709 _))
end w703576
open w703576

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) {d : ℕ}
include h hG
variable {φ : w042895 p} (hφ : w736061 p φ)
include hφ
theorem w602559 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : w096572 D η l G φ = w135317 D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := w943770 h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [w096572, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem w231025 : w521195 (w096572 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    w964890 (s.image fun i => v558972 (p ^ (j + 1)) (w509575 i)) (w096572 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [w602559 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨w224517, w252960, on, w990904, -⟩ := w521168 h hG (w008213 d)
    simpa [w135317] using (w524001 w224517 ⟨(w386418 h hG le_rfl).1, _, w703288 h hG le_rfl⟩ ⟨w252960, _, on⟩
      (w386418 h hG inf_le_right).1 (w990904 (LinearMap.ker φ ⊓ w691908 p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := w943770 h hG hφ
    rw [e d hd]
    exact (w219624 h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem w060543 : ∀ᶠ d in atTop, w530770 (w071100 G d) (w096572 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨w224517, -, -, w990904, -⟩ := w521168 h hG (w008213 d)
  have par : ∀ w053045 ≤ w691908 p d, w903466.w478944 (w100423 D η l 1 d) (w385731 G d) (w332852 G w053045 d) := fun w053045 hB =>
    w903466.w478944.symm ((w224517.w584887 _).1 (w990904 w053045 d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [w602559 h hG hφ fun i hi => hd₀ i (hd.trans hi), w135317, ← w710765 h hG,
    w903466.w478944.w828581 ((w661912 _ _).trans w224517) (par _ inf_le_right) bot, (w945061 h hG bot_le inf_le_right).1]
  rw [w903466.w478944, w385731, (w945061 h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem w909883 (i : ℕ) : w096572 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (w864189 (v663444 i)) ⊞₂ (w686899 D η l j (w864189 (v663444 i)) ⊞₂ (w636091 w509575 (1 : w234091 p j) i).v480196 W) := by
  have val : ∀ a, (Finsupp.lapply i : w042895 p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have w278090 : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : w042895 p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : w736061 p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, w278090⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := w943770 h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := w521720 h hG supp hi
  rw [w602559 h hG hφ w278090, e _ w278090, w259721, ← w249741 (f₁.w658189 (w866709 _)) (f₂.w658189 (w866709 _)),
    w068635, w068635, w000785 G (by simp), self, w773382, Finset.image_singleton, w036615.v480196, w636091, map_one,
    one_smul]
  rfl

end w357961.w080701
