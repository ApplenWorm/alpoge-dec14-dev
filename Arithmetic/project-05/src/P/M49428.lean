module

public import P.M01175
import P.M54777

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w919496
variable {L : Type*} [Lattice L] [w919496 L]
theorem w950182 : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := w391512 (x ⊔ y) z
  have e₂ := w391512 y z
  have e₃ := w391512 x (y ⊓ z)
  have e₄ := w391512 x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) v762035 : IsModularLattice L := w950182
theorem w472769 {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem w088851 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem w858848 (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (w472769 inf_le_left)
theorem w759258 (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [w391512 a b]
theorem w644840 {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem w427529 {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (w088851 inf_le_left (sub_nonpos.1 h))
theorem w473026 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [w759258, w759258]; exact sub_le_sub_right (w472769 (sup_le_sup_right h b)) _
theorem w895721 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (w472769 (inf_le_inf_left a h)) _
theorem w800780 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := w473026 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem w650781 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := w895721 a (le_sup_left : b ≤ b ⊔ c)
  rwa [w759258, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← w759258] at this
theorem w668624 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := w800780 b c a
  have h₂ := w472769 (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem w055940 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := w668624 (a ⊔ a') (b ⊔ a') b
  have h₁ := w650781 a b a'
  have h₂ := w650781 a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem w449074 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := w668624 a (a ⊓ b') (b ⊓ b')
  have h₁ := w800780 a b b'
  have h₂ := w800780 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem w189959 (a b : L) : v560712 a b = rel a b + rel b a := by
  rw [w759258 a b, rel, v560712, inf_comm b a]; ring
theorem w678893 (a b : L) : 0 ≤ v560712 a b := sub_nonneg.2 (w472769 inf_le_sup)
theorem w217093 {a b : L} (h : a ≤ b) : v560712 a b = val b - val a := by rw [v560712, sup_eq_right.2 h, inf_eq_left.2 h]
theorem w557622 (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem w318761 (a b : L) : |val a - val b| ≤ v560712 a b := by
  rw [w189959, w557622, abs_le]; constructor <;> linarith [w858848 a b, w858848 b a]
theorem w886451 (a b c : L) : v560712 (a ⊔ c) (b ⊔ c) ≤ v560712 a b := by
  rw [w189959, w189959]; exact add_le_add (w650781 ..) (w650781 ..)
theorem w899867 (a b c : L) : v560712 (a ⊓ c) (b ⊓ c) ≤ v560712 a b := by
  rw [w189959, w189959]; exact add_le_add (w800780 ..) (w800780 ..)
theorem w112482 {L' : Type*} [Lattice L'] [w919496 L'] {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, w573381, ← w573381 (a ⊓ b)]; exact sub_le_sub_left (w472769 (hf.map_inf_le a b)) _
theorem w446086 {L' : Type*} [Lattice L'] [w919496 L'] {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a, val (f a) = val a) (a b : L) : v560712 (f a) (f b) ≤ v560712 a b := by
  rw [w189959, w189959]; exact add_le_add (w112482 hf w573381 a b) (w112482 hf w573381 b a)
theorem w445792 (a : L) : v560712 a a = 0 := by simp [v560712]
theorem w640794 (a b : L) : v560712 a b = v560712 b a := by rw [v560712, v560712, sup_comm, inf_comm]
theorem w654087 (a b c : L) : v560712 a c ≤ v560712 a b + v560712 b c := by
  simp only [w189959]; linarith [w668624 a b c, w668624 c b a]
theorem w015167 {a b : L} (h : v560712 a b = 0) : a = b := by
  rw [w189959] at h
  exact le_antisymm (w427529 (by linarith [w858848 b a])) (w427529 (by linarith [w858848 a b]))
@[reducible] def v424952 : MetricSpace L where
  dist := v560712
  dist_self := w445792
  dist_comm := w640794
  dist_triangle := w654087
  eq_of_dist_eq_zero := w015167
private theorem w653847 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem w387477 (a b : L) : rel a b ≤ v560712 a b := by linarith [w189959 a b, w858848 b a]
private theorem w957795 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a w994966 hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, w994966 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', w681963, h₁, h₂⟩ := hs e he _ (w994966 (n + 1))
      exact ⟨e', w681963, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (w472769 hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have w774095 : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => w472769 (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => w427529 (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => w427529 (ge_of_tendsto' h0 fun n => ?_)⟩, w774095 ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (w994966 n)
    calc rel x b ≤ rel e (a n) := (w895721 x (hab n)).trans (w473026 h₁ _)
      _ ≤ M - val (a n) := (w653847 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (w895721 b (hy (w994966 n))).trans (by rw [w653847 (hab n), w774095])
private theorem w495086 (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (w895721 (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [w759258, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have w108786 : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, w573381⟩ := w957795 (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, w108786⟩
  refine ⟨b, ?_, w573381.2 w108786⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem w841889 (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → v560712 (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => v560712 (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    w495086 _ (by positivity) fun k =>
      (w387477 ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb w573381 using hb
  have w108786 : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((w318761 (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [w472769 (w108786 n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => w678893 ..) (fun n => ?_) h0⟩
  have h₁ := w654087 (u n) (b n) x
  rw [w217093 (w108786 n), w640794 (b n), w217093 (hx n)] at h₁
  linarith [w573381 n]
theorem v452909 : @CompleteSpace L (v424952 (L := L)).toUniformSpace := by
  let := v424952 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := w841889 u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem v482028 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := w957795 hs ne hb
@[reducible] private def v757872 : w919496 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  w391512 a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [w391512 (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem w701853 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, w573381⟩ := @v482028 Lᵒᵈ _ v757872 s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => w472769 (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (w573381.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem w645728 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, v560712 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => v560712 (a n) b) atTop (𝓝 0) := by
  let := v424952 (L := L)
  have := v452909 (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem w313745 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => v560712 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => v560712 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine w427529 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := w668624 x (a i) y
  have h₂ := (w473026 hi y).trans (w387477 ..)
  linarith [w387477 x (a i), w640794 x (a i)]
theorem w865955 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := v482028 mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => w472769 le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem w132016 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @w865955 Lᵒᵈ _ v757872 _ s
def v510590 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, v560712 a b < ε}
theorem w897119 (s : Set L) : s ⊆ v510590 s := fun a ha ε hε => ⟨a, ha, by rwa [w445792]⟩
theorem w775922 (s : Set L) : v510590 (v510590 s) = v510590 s := by
  refine (w897119 _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [w654087 a b c]⟩
theorem w954965 {s : Set L} (h : SupClosed s) : SupClosed (v510590 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := w886451 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w886451 a a' b]
theorem w323846 {s : Set L} (h : InfClosed s) : InfClosed (v510590 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := w899867 b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w899867 a a' b]
end w919496

namespace w694147
@[reducible] def w263992 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : w919496 L] (h : val (⊥ : L) = 0) :
    w694147 L where
  __ := i
  __ := j
  sSup s := (w919496.w865955 s).choose
  sInf s := (w919496.w132016 s).choose
  isLUB_sSup s := (w919496.w865955 s).choose_spec
  isGLB_sInf s := (w919496.w132016 s).choose_spec
  tow919496 := v
  val_bot := h
variable {L : Type*} [w694147 L]
theorem w919790 (a : L) : 0 ≤ val a := val_bot (L := L) ▸ w919496.w472769 bot_le
theorem w021539 (a : L) : val a ≤ v296260 L := w919496.w472769 le_top
theorem w009076 : 0 ≤ v296260 L := w919790 ⊤
theorem w974805 {a : L} (h : val a ≤ 0) : a = ⊥ := (w919496.w088851 bot_le (by rwa [val_bot])).symm
theorem w614521 {a : L} (h : v296260 L ≤ val a) : a = ⊤ := w919496.w088851 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem w377091 (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, w573381⟩ := w919496.v482028 h.directedOn_range (Set.range_nonempty a)
    ⟨v296260 L, Set.forall_mem_image.2 fun x _ => w021539 x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at w573381
theorem w213685 (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, w573381⟩ := w919496.w701853 h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => w919790 x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at w573381
omit [Nonempty ι] in
private theorem w742057 {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem w807817 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := w377091 h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (w919496.w088851 hf.le_map_iSup (sub_nonpos.1 (w742057 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (w919496.w472769 (le_iSup (fun i => f (a i)) i)) _).trans (w573381 _ _ (le_iSup a i))
private theorem w431490 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := w213685 h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine w919496.w088851 hf.map_iInf_le (sub_nonpos.1 (w742057 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (w919496.w472769 (iInf_le (fun i => f (a i)) i)) _).trans (w573381 _ _ (iInf_le a i))
theorem w140345 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine w807817 (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := w919496.w800780 x y b
  rw [w919496.w653847 (inf_le_inf_right b hxy), w919496.w653847 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem w274495 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine w431490 (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := w919496.w650781 x y b
  rw [w919496.w653847 (sup_le_sup_right hxy b), w919496.w653847 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem w285800 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := w807817 hf w573381 h
theorem w195941 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := w431490 hf w573381 h
end Directed
theorem w446637 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => w919496.w472769 (h hij)) (w377091 h.directed_le)
theorem w630051 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => w919496.w472769 (h hij)) (w213685 h.directed_ge)
theorem w157497 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (w377091 mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [w919496.w472769 hle]⟩
theorem w962479 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (w213685 anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [w919496.w472769 hle]⟩
theorem w694437 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (w446637 (a := fun n => (c n).1) h).sub_const _⟩
theorem w477031 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (w630051 (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def w330049 (b a : L) : w919496 (Set.Icc b a) where
  val c := val c.1 - val b
  w391512 c d := by
    have := w919496.w391512 c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (w919496.strict (L := L) h) _
  up c h _ := w694437 c h
  down c h _ := w477031 c h
instance w936293 (b a : L) [Fact (b ≤ a)] : w694147 (Set.Icc b a) :=
  @w263992 (Set.Icc b a) _ _ (w330049 b a) (sub_self (val b))
theorem w044361 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end w694147

theorem w526293 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := w433123.w701521 hx hy s t

end w357961
