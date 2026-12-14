module

public import P.M12329

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w151609

theorem w862020 (g : w234091 p j) (i : ℕ) :
    w205776 (w687699 _ w509575 g)⁻¹ (w864189 (v099498 g i)) = v724479 (p ^ (j + 1)) (w509575 i) := by
  rw [← map_inv, w257700 w509575 w176721, ← w037283]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem w358161 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) := w501424 (w479567 g i)

theorem w528607 {g : w234091 p j} {i : ℕ} {y : W.M.F} (hy : v050344 (w864189 (v099498 g i)) y) : (w636091 w509575 g i).w662836 y :=
  hy.on (le_of_eq (w022300 g i).symm)

theorem w837591 {q i : ℕ} {s : Finset ℕ} : v558972 q (w509575 i) ∈ s.image (fun l => v558972 q (w509575 l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => v558972 q (w509575 l)) fun _ _ e => w509575.injective (congrArg Prod.snd e)

theorem w825548 {q n i : ℕ} : v558972 q (w509575 i) ∈ w490805 q w509575 n ↔ i < n := w837591.trans Finset.mem_range

theorem w644083 {g : w234091 p j} {i n : ℕ} (hg : w666990.w231743 g n) (hi : i < n) {y : W.M.F}
    (hy : (w636091 w509575 g i).w662836 y) : w964890 (w490805 (p ^ (j + 1)) w509575 n) y := by
  have := (w964890.mono hy (Finset.singleton_subset_iff.2 (w825548.2 hi))).renaming (w480470 w509575 w176721 hg)
  rwa [w636091, smul_inv_smul] at this

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem w840217 {g : w234091 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : v050344 (fun ω α => w864189 (v099498 g (ι α)) ω) y) : (w636091 w509575 g i).w932892 W y := by
  have dep : DependsOn (w205776 (w687699 _ w509575 g)⁻¹ fun ω α => w864189 (v099498 g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => v558972 (p ^ (j + 1)) (w509575 l) : Finset v642603) : Set v642603) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (w862020 g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [v724479, v724479, e _ (Finset.mem_coe.2 (w837591.2 (by simp)))]
  refine ((hy.smul _).w658189 dep).v187697 ?_
  rw [w636091, Finset.disjoint_singleton_left, w837591]
  simpa using hι

theorem w152761 {g : w234091 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : v050344 (w864189 (v099498 g l)) y) :
    (w636091 w509575 g i).w932892 W y :=
  w840217 (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem w630669 {g : w234091 p j} {i : ℕ} (hg : ∀ l < i, v099498 g l = v663444 l) {y : W.M.F}
    (hy : v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 i)) y) : (w636091 w509575 g i).w932892 W y := by
  refine w840217 (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => v724479 (p ^ (j + 1)) (w509575 l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, w864189, w037283] at this
  rw [w216583 w509575 w176721 i] at this
  exact this

theorem w083884 {g : w234091 p j} {i n : ℕ} (hg : w666990.w231743 g n) (hi : i < n) {I : Finset v642603}
    (hI : Disjoint (w490805 (p ^ (j + 1)) w509575 n) I) {y : W.M.F} (hy : w964890 I y) : (w636091 w509575 g i).w932892 W y := by
  have fix : (w687699 _ w509575 g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (w480470 w509575 w176721 hg) hI.symm).symm
  rw [w036615.w932892, w636091, fix]
  exact hy.v187697 (hI.mono_left (Finset.singleton_subset_iff.2 (w825548.2 hi)))

theorem w725068 {B : w036615} {x y u : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hu : B.w932892 W u) :
    w530770 (x ⊞₂ y) u = w530770 y u := by
  have cone : w848504 (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, w903466.v720974 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (w224828 a b x).symm⟩⟩
  have := w280000 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (w607628 B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem w079459 (g : w234091 p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, w521195 (x l) ∧ v050344 (w864189 (v099498 g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := w525773 (w834876.1 (w407738 g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem w158449 (g : w234091 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, w521195 (x l) ∧ v050344 (w864189 (v099498 g l)) (x l)) : w381257 s x = x i ⊞₂ w381257 (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := w079459 g s hx
  rw [← w665105 h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem w660159 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : w381257 s x = w381257 s y := by
  rw [w381257, w381257, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem w040060 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) {φ : w042895 p}
    (hφ : w736061 p φ) {n : ℕ} (hn : w910661 p n φ) :
    ∃ I, Disjoint (w490805 (p ^ (j + 1)) w509575 n) I ∧ w964890 I (w096572 D η l G φ) := by
  obtain ⟨m, hm⟩ := (w736061.v142046 hφ).exists
  refine ⟨_, ?_, (w231025 h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [w825548, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
include h hG

theorem w907751 : w762319 (G.up (j + 1)) := (hG.w649889 h j.le_succ).1

theorem w891702 {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w521195 (G.up (j + 1) (w864189 a)) ∧ v050344 (w864189 a) (G.up (j + 1) (w864189 a)) :=
  ⟨(w907751 h hG).w252960 _ (w501424 ha), (w907751 h hG).eqv.v062926 (w501424 ha)⟩

theorem w008073 {a : w617383 p j} (ha : w135277 a ≠ 0) : w521195 (w419586 G (w864189 a)) ∧ v050344 (w864189 a) (w419586 G (w864189 a)) :=
  ⟨(hG.w628497 h).w252960 _ (w501424 ha), (hG.w628497 h).eqv.v062926 (w501424 ha)⟩

theorem w441248 {a : w617383 p j} (ha : w135277 a ≠ 0) : w521195 (w686899 D η l j (w864189 a)) ∧ v050344 (w864189 a) (w686899 D η l j (w864189 a)) :=
  ⟨(hG.w955512 h).w252960 _ (w501424 ha), (hG.w955512 h).eqv.v062926 (w501424 ha)⟩

theorem w170332 {a : w617383 p j} (ha : w135277 a ≠ 0) : w225675 (G.up (j + 1) (w864189 a)) ^ 2 = j * v489123 η :=
  hG.w803044 h ((w501424 ha).comp (w884073 j.le_succ))

theorem w036544 (g : w234091 p j) (i : ℕ) (s : Finset ℕ) : (w636091 w509575 g i).w932892 W (w151294 G g (s.erase i)) :=
  (w636091 w509575 g i).w980889.1.w381257 fun k hk =>
    w152761 (Finset.ne_of_mem_erase hk) (w891702 h hG (w479567 g k)).2

theorem w383206 (g : w234091 p j) (i : ℕ) : ∀ᶠ n in atTop,
    w071100 G n = G.up (j + 1) (w864189 (v099498 g i)) ⊞₂ w151294 G g ((Finset.range n).erase i) := by
  filter_upwards [w694488 h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact w158449 g (Finset.mem_range.2 hi) fun k => w891702 h hG (w479567 g k)

theorem w872279 (g : w234091 p j) (i : ℕ) : ∀ᶠ n in atTop, w332852 G (Submodule.span (ZMod p) {w135277 (v099498 g i)}) n =
    w419586 G (w864189 (v099498 g i)) ⊞₂ w151294 G g ((Finset.range n).erase i) := by
  filter_upwards [w666990.w902114 g, eventually_gt_atTop i] with n hn hi
  rw [w573309 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, w251783,
    w158449 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), w151294]
  · exact congrArg _ (w660159 fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [w008073 h hG (w479567 g k), w891702 h hG (w479567 g k)]

theorem w617455 {g : w234091 p j} {i : ℕ} {u : W.M.F} (hu : (w636091 w509575 g i).w932892 W u) : ∀ᶠ n in atTop,
    w530770 (w332852 G (Submodule.span (ZMod p) {w135277 (v099498 g i)}) n) u = w530770 (w071100 G n) u ∧
    w530770 (w151294 G g ((Finset.range n).erase i)) u = w530770 (w071100 G n) u := by
  filter_upwards [w383206 h hG g i, w872279 h hG g i] with n hV hz
  have hf := w008073 h hG (w479567 g i)
  have hG' := w891702 h hG (w479567 g i)
  rw [hV, hz, w725068 hf.1 (w528607 hf.2) (w036544 h hG g i _) hu,
    w725068 hG'.1 (w528607 hG'.2) (w036544 h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem w789097 {a : w617383 p j} (ha : w135277 a ≠ 0) {x : w583508 W (j + 1)} (hx : Eqv x) (hle : Le x (w851296 W))
    (hip : ∀ L, w369767 L → w530770 (x L) (G.up (j + 1) L) = j * v489123 η) : ∀ᶠ n in atTop, w530770 (w071100 G n) (x (w864189 a)) = j * v489123 η := by
  obtain ⟨g, rfl⟩ := w080288 ha
  filter_upwards [w800500 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    w413497 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem w165904 {a : w617383 p j} (ha : w135277 a ≠ 0) : ∀ᶠ n in atTop, w530770 (w071100 G n) (w419586 G (w864189 a)) = j * v489123 η :=
  w789097 h hG ha (hG.w628497 h).eqv (hG.w310133 h) fun _ hL => (hG.w351929 h hL).1

theorem w049705 {a : w617383 p j} (ha : w135277 a ≠ 0) : ∀ᶠ n in atTop, w530770 (w071100 G n) (w851296 W (w864189 a)) = j * v489123 η :=
  w789097 h hG ha w401404 w291415 (hG.w649889 h j.le_succ).2.2.2.2.1

theorem w615506 {a : w617383 p j} (ha : w135277 a ≠ 0) : ∀ᶠ n in atTop, w530770 (w071100 G n) (G.up (j + 1) (w864189 a)) = j * v489123 η :=
  (w571722 a).mono fun n hn => by rw [← w710765 h hG, w145789 h hG bot_le ha hn]

theorem w810805 (n : ℕ) : w530770 (w071100 G n) (w071100 G n) = n * (j * v489123 η) := by
  rw [← w710765 h hG, (w945061 h hG bot_le bot_le).1]
  simp

theorem w110241 {w053045 : Submodule (ZMod p) (v954643 p)} {n : ℕ} (hB : w053045 ≤ w691908 p n) :
    w530770 (w071100 G n) (w332852 G w053045 n) = n * (j * v489123 η) := by
  rw [← w710765 h hG, (w945061 h hG bot_le hB).1]
  simp

theorem w210678 {d : v954643 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ w691908 p n) :
    w225675 (w332852 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * v489123 η) + Real.log p := by
  rw [← w206583, (w945061 h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem w495519 (d : v954643 p) : w668408 (w071100 G) (w332852 G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (w186072 d).exists
  w305012 h hG hn

end w151609

end w357961.w080701
