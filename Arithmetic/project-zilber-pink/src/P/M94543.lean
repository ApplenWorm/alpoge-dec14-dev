module
public import P.M86371
public import P.M91208
public import P.M29110

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w265864
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime]

section w397902
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem w317289 (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by
  simp only [w025060, mul_comm]

theorem w020824 (γ : ℝ → ℝ≥0) : w025060 p γ 0 = 0 := by
  simp [w025060]

theorem w065309 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : w727035 p γ)
    (hf : ∀ i ∈ s, w727035 p (f i)) : w025060 p γ (∑ i ∈ s, f i) = ∑ i ∈ s, w025060 p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w020824]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w298957 hf.1.1 (w727035.v078602 hf.2).1 hγ.1, ih hf.2]

abbrev w158275 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • w609296 η l

omit [Fact p.Prime] in
theorem w011046 (h : w080701.w478944 p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.v596482, h.w173977]

theorem w650797 (h : w080701.w478944 p η l) :
    w025060 p (w158275 η l) (w158275 η l) = lo η l ^ 2 * v489123 η := by
  have w281919 : 0 ≤ lo η l := le_trans (by linarith [h.v596482]) (w011046 h)
  have e : ∀ μ, (w158275 η l μ : ℝ) * w158275 η l μ = lo η l ^ 2 * (w609296 η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ, Real.coe_toNNReal _ w281919, sq]
  simp only [w025060, e, MeasureTheory.integral_const_mul, h.w172837.1]

theorem w846068 {l' : ℝ} (h : v579514 η l ≤ lo η l') : w025060 p (w158275 η l) (w158275 η l') = 0 := by
  have e : ∀ μ, (w158275 η l μ : ℝ) * w158275 η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ w247121 η l
    · have : μ ∉ w247121 η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [w609296, this]
    · simp [w609296, hμ]
  unfold w025060
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem w544810 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) :
    w025060 p (∑ l ∈ Λ, w158275 η l) (∑ l ∈ Λ, w158275 η l) =
      ∑ l ∈ Λ, w025060 p (w158275 η l) (w158275 η l) := by
  have pf : ∀ l ∈ Λ, w727035 p (w158275 η l) := fun l hl => (w516697 (hI l hl)).smul _
  rw [w065309 (w727035.v078602 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [w317289, w065309 (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [w317289]
    exact w846068 (h.w821279 l' hl' l hl lt)
  · exact w846068 (h.w821279 l hl l' hl' lt)

theorem w722576 {U : Set ℝ} (h : w247121 η l ⊆ U) : w158275 η l ≤ w868153 U := by
  intro μ
  by_cases hμ : μ ∈ w247121 η l
  · simp [w609296, w868153, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [w609296, hμ]

theorem w455672 (h : w080701.w478944 p η l) {t : ℝ} (ht : 0 < t) (w038255 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * v489123 η) ≤ 4 * t * w025060 p (w158275 η l) (w158275 η l) ∧
      2 * (η * l) ^ 2 * v489123 η ≤ 8 * t * w025060 p (w158275 η l) (w158275 η l) := by
  rw [w650797 h]
  have w512593 := h.w512593
  have w173977 := h.w173977
  have w079641 := h.v596482
  have hw : 2 * η / 3 ≤ v489123 η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold v489123
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have w133629 : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη w512593.le
  have w579066 : 0 ≤ v489123 η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * v489123 η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * v489123 η) * (2 * L ^ 2) * (2 * v489123 η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * v489123 η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this w579066]
end w397902

variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem w573246 {ℒ : Set W.M.F} (h : w062227 ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.v084743 ha hb (h.box _ hc _ hd), ← h.v084743 hb hc hd, w661912 b c, h.v084743 hc hb hd,
    ← h.v084743 ha hc (h.box _ hb _ hd)]

theorem w126647 {A B : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 A B)) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧
    (∀ {γ j}, w727035 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, w727035 p γ → w727035 p γ' → j ≤ n → j' ≤ n →
      w530770 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : w369767 fun ω α => ![A, B] α ω := by
    convert hE.comp (w546029 (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, w775305⟩ := S.w500293 two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    w775305 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem w862273 (hγ : w727035 p γ) (hγ' : w727035 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨w871664, w918499, -⟩ := w250976.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := w126647 S hE
  rw [S.w726535 hγ hγ' hj w871664, S.w726535 hγ hγ' hj' w918499]
  exact w573246 flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem w144397 (hγ : w727035 p γ) {j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
    {u : W.M.F} (hu : w406324 u) : 0 ≤ w530770 u (S.G γ n j E) := by
  rw [w044525]
  exact w398690 (S.w907751 hγ hj) (S.w515524 hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : w131897 → ZMod (p ^ (m + 1))}

abbrev w470140 (γ : ℝ → ℝ≥0) (X Y : w131897 → ZMod (p ^ (m + 1))) : OnePoint (w702044 p) → W.M.F :=
  w027680 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev w332852 (γ : ℝ → ℝ≥0) (X Y : w131897 → ZMod (p ^ (m + 1))) : OnePoint (w702044 p) → W.M.F :=
  w646496 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev w704305 (γ : ℝ → ℝ≥0) (X Y : w131897 → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  w910430 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : w369767 (v908891 X Y))
include hE

omit [W.IsDense] in
private theorem w619706 (c : ℕ) :
    w369767 (v908891 (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using w695525.w440379 hE 1 c

omit [W.IsDense] in
theorem w082672 : w369767 (v908891 (fun ω => X ω + Y ω) Y) := by
  simpa using w619706 hE 1

theorem w077495 (hγ : w727035 p γ) (hγ' : w727035 p γ') (v) :
    w470140 S (γ + γ') X Y v = w470140 S γ X Y v ⊞₂ w470140 S γ' X Y v := by
  obtain ⟨w275999, w292639, -⟩ := w250976.1 hE
  simp only [w470140, w027680]
  rw [w862273 S hγ hγ' le_rfl m.le_succ (w082672 hE), S.w726535 hγ hγ' le_rfl w275999,
    S.w726535 hγ hγ' le_rfl w292639, w941009]

theorem w687362 (hγ : w727035 p γ) (hγ' : w727035 p γ') (v) :
    w332852 S (γ + γ') X Y v = w332852 S γ X Y v ⊞₂ w332852 S γ' X Y v := by
  obtain ⟨-, w292639, -⟩ := w250976.1 hE
  simp only [w332852, w646496]
  rw [w862273 S hγ hγ' le_rfl m.le_succ hE,
    S.w726535 hγ hγ' le_rfl (w250976.1 (w082672 hE)).1, S.w726535 hγ hγ' le_rfl w292639, w941009]

omit [W.IsDense] in
theorem w143743 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, w369767 E → w704569 E (v908891 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (w470140 S γ X Y v) ∧ P (w332852 S γ X Y v) := by
  obtain ⟨w275999, w292639, -⟩ := w250976.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y w292639 fun _ _ e => congrArg Prod.snd e
  have tX := top X w275999 fun _ _ e => congrArg Prod.fst e
  have w393421 := top Y w292639 fun _ _ e => congrArg Prod.snd e
  have w014643 := top _ (w250976.1 (w082672 hE)).1 fun _ _ e => by
    simp only [v908891, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨w419159 tX (box _ _ w014643 low) w393421 v, w419159 (box _ _ tX low) w014643 w393421 v⟩

theorem w168289 (hγ : w727035 p γ) (v) :
    v050344 (v908891 X Y) (w470140 S γ X Y v) ∧ v050344 (v908891 X Y) (w332852 S γ X Y v) :=
  w143743 S hE (P := fun x => v050344 (v908891 X Y) x) (fun _ _ hx hy => (w140289 _).1.box _ hx _ hy)
    (fun _ hj _ w745764 f => ((S.w907751 hγ hj).eqv.v062926 w745764).mono f) v

theorem w614058 (hγ : w727035 p γ) {u : W.M.F} (hu : w406324 u) (v) :
    0 ≤ w530770 u (w470140 S γ X Y v) ∧ 0 ≤ w530770 u (w332852 S γ X Y v) :=
  w143743 S hE (P := fun x => 0 ≤ w530770 u x)
    (fun _ _ hx hy => (w142346 u).1.box _ hx _ hy)
    (fun _ hj _ w745764 _ => w144397 S hγ hj w745764 hu) v

theorem w650371 (hγ : w727035 p γ) (hγ' : w727035 p γ') (le : γ ≤ γ') :
    w225675 (v090231 p (w592841 p) (w470140 S γ X Y)) ^ 2 ≤
      w530770 (v090231 p (w592841 p) (w470140 S γ X Y)) (v090231 p (w592841 p) (w470140 S γ' X Y)) ∧
    w225675 (v090231 p (w592841 p) (w332852 S γ X Y)) ^ 2 ≤
      w530770 (v090231 p (w592841 p) (w332852 S γ X Y)) (v090231 p (w592841 p) (w332852 S γ' X Y)) := by
  have hd := hγ'.v121055 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨w418864 p (r := w470140 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    w418864 p (r := w332852 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← w077495 S hE hγ hd, sum]
  · rw [w044525]
    exact (w614058 S hE hd ((w448632 (fun v _ => (w168289 S hE hγ v).1) s).w982659 hE.1) v).1
  · rw [← w687362 S hE hγ hd, sum]
  · rw [w044525]
    exact (w614058 S hE hd ((w448632 (fun v _ => (w168289 S hE hγ v).2) s).w982659 hE.1) v).2

private theorem w208772 (hγ : w727035 p γ) (s : ZMod p) :
    w704305 S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.w826114 (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [w704305, w910430]
  rw [← sh]

theorem w342212 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    w530770 (w704305 S γ X Y s) (w704305 S γ' X Y s) = (8 * m + 5) * w025060 p γ γ' := by
  obtain ⟨w871664, w292639, -⟩ := w250976.1 (w619706 hE s.val)
  obtain ⟨ℒ, flat, mem, w775305⟩ := w126647 S (w619706 hE s.val)
  have w915083 : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      w530770 (x ⊞₂ y) (z ⊞₂ w) = w530770 x z + w530770 x w + w530770 y z + w530770 y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), w044525 _ z, w044525 _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, w044525 z, w044525 z, w044525 w, w044525 w]
    ring
  obtain ⟨w845128, w841755⟩ := mem hγ le_rfl
  obtain ⟨-, w871141⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [w208772 S hE hγ, w208772 S hE hγ', w915083 (flat.box _ w845128 _ w841755) (flat.box _ w845128 _ w871141)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), w915083 w845128 w841755 ma' mb', w915083 w845128 w841755 ma' mc',
    w915083 w845128 w871141 ma' mb', w915083 w845128 w871141 ma' mc', w044525 (S.G γ _ _ Y), w044525 (S.G γ _ m Y),
    w775305 hγ hγ' le_rfl le_rfl, w775305 hγ hγ' le_rfl m.le_succ, w775305 hγ' hγ le_rfl le_rfl,
    w775305 hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (w745764 : w369767 E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' w745764
  simp only [w911996.G, g le_rfl le_rfl w871664, g le_rfl le_rfl w292639, g le_rfl m.le_succ w292639,
    g m.le_succ le_rfl w292639, g m.le_succ m.le_succ w292639, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem w311569 (hγ : w727035 p γ) (s : ZMod p) : w225675 (w704305 S γ X Y s) ^ 2 = (8 * m + 5) * w025060 p γ γ := by
  rw [← w206583, w342212 S hE hγ hγ s]

theorem w444880 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    dist (w704305 S γ X Y s) (w704305 S γ' X Y s) ^ 2 = (8 * m + 5) * w629832 p γ γ' := by
  have e := w342212 S hE hγ hγ' s
  have n1 := w311569 S hE hγ s
  have w570428 := w311569 S hE hγ' s
  rw [w530770] at e
  rw [w978063 hγ.1 hγ'.1]
  linarith

theorem w627479 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    w704305 S (γ + γ') X Y s = w704305 S γ X Y s ⊞₂ w704305 S γ' X Y s := by
  obtain ⟨w871664, w292639, -⟩ := w250976.1 (w619706 hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := w126647 S (w619706 hE s.val)
  obtain ⟨w845128, w841755⟩ := mem hγ le_rfl
  obtain ⟨-, w871141⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [w208772 S hE (hγ.add hγ'), w208772 S hE hγ, w208772 S hE hγ', S.w726535 hγ hγ' le_rfl w871664,
    S.w726535 hγ hγ' le_rfl w292639, S.w726535 (n := m + 1) hγ hγ' m.le_succ w292639,
    w573246 flat w845128 ma' w841755 mb', w573246 flat w845128 ma' w871141 mc']
  exact w573246 flat (flat.box _ w845128 _ w841755) (flat.box _ ma' _ mb') (flat.box _ w845128 _ w871141)
    (flat.box _ ma' _ mc')

theorem w433627 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, w727035 p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, w530770 u (w704305 S (f i) X Y s) ≤ w530770 u (w704305 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := w311569 S hE w727035.v665726 s
    rw [w020824, mul_zero, sq_eq_zero_iff, w225675, dist_eq_zero] at this
    simp [this, w530770, w225675]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w627479 S hE hf.1 (w727035.v078602 hf.2)]
    linarith [ih hf.2, w828581 u (w704305 S (f a) X Y s) (w704305 S (∑ i ∈ t, f i) X Y s)]

end w357961.w534253.w357961.w560388.w265864
