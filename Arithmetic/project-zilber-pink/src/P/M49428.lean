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
theorem w472769 {a b : L} (h : a ≤ b) : val a ≤ val b := w919496.strict.monotone h
theorem w088851 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (w919496.strict hlt))
private theorem w114807 {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [w919496.w391512 x y, w472769 h]
private theorem w682746 {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [w919496.w391512 x y, w472769 h]
theorem w950182 : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (w088851 (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [w919496.w391512 (x ⊔ y) z, w919496.w391512 x (y ⊓ z), w919496.w391512 x y,
    w919496.w391512 y z, w472769 (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    w472769 (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) v762035 : IsModularLattice L := w950182
theorem w858848 (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [w472769 (inf_le_left : a ⊓ b ≤ a)]
theorem w759258 (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [w919496.w391512 a b]
theorem w644840 {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem w427529 {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (w088851 inf_le_left (by linarith))
theorem w473026 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [w759258, w759258]; linarith [w472769 (sup_le_sup_right h b)]
theorem w895721 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [w472769 (inf_le_inf_left a h)]
theorem w800780 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [w682746 (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    w472769 (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem w650781 (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [w759258, w759258]
  linarith [w114807 (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    w472769 (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem w668624 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [w682746 (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    w472769 (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem w055940 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [w759258, w759258, w759258]
  linarith [w114807 (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    w472769 (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem w449074 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [w682746 (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    w472769 (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem w189959 (a b : L) : v560712 a b = rel a b + rel b a := by
  unfold v560712 rel; rw [inf_comm b a]; linarith [w919496.w391512 a b]
theorem w678893 (a b : L) : 0 ≤ v560712 a b := by
  rw [w189959]; linarith [w858848 a b, w858848 b a]
theorem w217093 {a b : L} (h : a ≤ b) : v560712 a b = val b - val a := by
  unfold v560712; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem w557622 (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem w318761 (a b : L) : |val a - val b| ≤ v560712 a b := by
  rw [abs_le, w189959, w557622]
  constructor <;> linarith [w858848 a b, w858848 b a]
theorem w886451 (a b c : L) : v560712 (a ⊔ c) (b ⊔ c) ≤ v560712 a b := by
  rw [w189959, w189959]; linarith [w650781 a b c, w650781 b a c]
theorem w899867 (a b c : L) : v560712 (a ⊓ c) (b ⊓ c) ≤ v560712 a b := by
  rw [w189959, w189959]; linarith [w800780 a b c, w800780 b a c]
theorem w112482 {L' : Type*} [Lattice L'] [w919496 L'] {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [w573381 a, w573381 (a ⊓ b), w472769 (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem w446086 {L' : Type*} [Lattice L'] [w919496 L'] {f : L → L'} (hf : Monotone f)
    (w573381 : ∀ a, val (f a) = val a) (a b : L) : v560712 (f a) (f b) ≤ v560712 a b := by
  rw [w189959, w189959]; linarith [w112482 hf w573381 a b, w112482 hf w573381 b a]
theorem w445792 (a : L) : v560712 a a = 0 := by simp [v560712]
theorem w640794 (a b : L) : v560712 a b = v560712 b a := by unfold v560712; rw [sup_comm, inf_comm]
theorem w654087 (a b c : L) : v560712 a c ≤ v560712 a b + v560712 b c := by
  rw [w189959, w189959, w189959]; linarith [w668624 a b c, w668624 c b a]
theorem w015167 {a b : L} (h : v560712 a b = 0) : a = b := by
  rw [w189959] at h
  exact le_antisymm (w427529 (by linarith [w858848 b a]))
    (w427529 (by linarith [w858848 a b]))
@[reducible] def v424952 : MetricSpace L where
  dist := v560712
  dist_self := w445792
  dist_comm := w640794
  dist_triangle := w654087
  eq_of_dist_eq_zero := fun h => w015167 h
private theorem w653847 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem w387477 (a b : L) : rel a b ≤ v560712 a b := by
  rw [w189959]; linarith [w858848 b a]
private theorem w152813 {S : ℕ → L} {b c : L} (w773264 : ∀ k, S k ≤ b)
    (w573381 : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from w427529 (by linarith [le_of_tendsto' w573381 h])
  exact fun k => by linarith [w895721 b (hc k), w653847 (w773264 k)]
private theorem v113546 {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem v482028 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' w150854 w341152 using hws
  obtain ⟨t, w082701, w654578, w122475⟩ := v113546 hs w150854
  have w974735 : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, w082701 n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (w341152 n) ▸ w472769 (w122475 n)) w974735
  obtain ⟨b, w802162, hvb⟩ := w919496.up t (monotone_nat_of_le_succ w654578)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact w974735 n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => w152813 w802162 hvb fun n => hc (w082701 n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    w427529 (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (w082701 n)
  linarith [w895721 x (w802162 n), w759258 x (t n), w472769 (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def w866600 : w919496 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  w391512 a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (w919496.w391512 (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (w919496.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, w573381⟩ := w919496.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, w573381.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, w573381⟩ := w919496.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, w573381.neg⟩
theorem w701853 {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := w866600 (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, w573381⟩ := v482028 (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ w472769 (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (w573381.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem w495086 (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := w895721 (v (k + 1)) (le_partialSups v k)
      rw [w759258, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, w246939, hvb⟩ := w919496.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => w152813 w246939 hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (w246939 k)
theorem v452909 : @CompleteSpace L (v424952 (L := L)).toUniformSpace := by
  let _ := v424952 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → v560712 (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    w495086 (fun k => u (N + k)) (by positivity) fun k => by
      refine (w387477 _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have w575102 : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have w800715 : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (w318761 (u n) (u 0))).1, w472769 (w575102 n)]
  obtain ⟨x, hxj, hvx⟩ := w919496.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact w800715 n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => w678893 _ _) (fun n => ?_) hg⟩
  change v560712 _ _ ≤ _
  linarith [w654087 (u n) (j n) x, w217093 (w575102 n), w640794 (j n) x, w217093 (hxj n),
    (hj n).2]
theorem w645728 (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, v560712 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => v560712 (a n) b) atTop (𝓝 0) := by
  let _ := v424952 (L := L)
  have _ : CompleteSpace L := v452909
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem w313745 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => v560712 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => v560712 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine w427529 (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [w668624 x (a i) y, w668624 (a i) (b i) y, w644840 hi, w387477 x (a i),
    w640794 x (a i), w387477 (b i) y]
theorem w865955 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := v482028 (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact w472769 le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem w132016 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := w865955 (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def v510590 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, v560712 a b < ε}
theorem w897119 (s : Set L) : s ⊆ v510590 s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [w445792]; exact hε⟩
theorem w775922 (s : Set L) : v510590 (v510590 s) = v510590 s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (w897119 _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [w654087 a b c]⟩
theorem w954965 {s : Set L} (h : SupClosed s) : SupClosed (v510590 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := w886451 b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w886451 a a' b]
theorem w323846 {s : Set L} (h : InfClosed s) : InfClosed (v510590 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := w899867 b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w899867 a a' b]
end w919496
namespace w694147
@[reducible] def w263992 (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : w919496 L]
    (h : val (⊥ : L) = 0) :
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
theorem w974805 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (w919496.w088851 bot_le (by rw [val_bot]; exact h)).symm
theorem w614521 {a : L} (h : v296260 L ≤ val a) : a = ⊤ := w919496.w088851 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem w377091 (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := w919496.v482028 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨v296260 L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact w021539 _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem w213685 (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := w919496.w701853 (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact w919790 _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem w742057 {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem w285800 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (w919496.w088851 (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := w377091 h
  refine w742057 (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [w573381 _ _ (le_iSup a i), w919496.w472769 (le_iSup (fun i => f (a i)) i)]
theorem w195941 {L' : Type*} [w694147 L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (w573381 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine w919496.w088851 (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := w213685 h
  refine w742057 (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [w573381 _ _ (iInf_le a i), w919496.w472769 (iInf_le (fun i => f (a i)) i)]
theorem w140345 (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  w285800 (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := w919496.w899867 y x b
      rw [inf_comm y, inf_comm x, w919496.w217093 hyx,
        w919496.w217093 (inf_le_inf_left b hyx)] at this
      linarith) h
theorem w274495 (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  w195941 (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := w919496.w886451 y x b
      rw [sup_comm y, sup_comm x, w919496.w217093 hyx,
        w919496.w217093 (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem w446637 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => w919496.w472769 (h hij)) (w377091 h.directed_le)
theorem w630051 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => w919496.w472769 (h hij)) (w213685 h.directed_ge)
theorem w157497 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (w377091 hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem w962479 {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (w213685 hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem w694437 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (w446637 (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem w477031 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (w630051 (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def w330049 (b a : L) : w919496 (Set.Icc b a) where
  val c := val c.1 - val b
  w391512 c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [w919496.w391512 c.1 d.1]
  strict _ _ h := sub_lt_sub_right (w919496.strict (L := L) h) _
  up c h _ := w694437 c h
  down c h _ := w477031 c h
instance w936293 (b a : L) [Fact (b ≤ a)] : w694147 (Set.Icc b a) :=
  @w263992 (Set.Icc b a) _ _ (w330049 b a) (sub_self (val b))
theorem w044361 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end w694147
theorem w526293 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  w433123.w701521 hx hy s t
end w357961
