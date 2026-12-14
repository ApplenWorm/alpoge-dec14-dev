module
public import P.M14186
public import P.M37994
public import P.M44058

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w265864
open w903466 w080701
variable {p : ℕ} [Fact p.Prime]

section w397902
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem w317289 (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by simp only [w025060, mul_comm]
theorem w020824 (γ : ℝ → ℝ≥0) : w025060 p γ 0 = 0 := by simp [w025060]
theorem w065309 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : w727035 p γ) (hf : ∀ i ∈ s, w727035 p (f i)) :
    w025060 p γ (∑ i ∈ s, f i) = ∑ i ∈ s, w025060 p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w020824]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, w727035 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w298957 (hf a (Finset.mem_insert_self a s)).1 (w727035.v078602 hs).1 hγ.1,
      ih hs]

abbrev w158275 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • w609296 η l

omit [Fact p.Prime] in
theorem w011046 (h : w080701.w478944 p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.w173977, h.w079641]
theorem w650797 (h : w080701.w478944 p η l) : w025060 p (w158275 η l) (w158275 η l) = lo η l ^ 2 * v489123 η := by
  have w281919 : 0 ≤ lo η l := by linarith [w011046 h, h.w079641]
  rw [← h.w172837.1, ← MeasureTheory.integral_const_mul, w025060]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ, w281919, pow_two]
theorem w846068 {l' : ℝ} (h : v579514 η l ≤ lo η l') : w025060 p (w158275 η l) (w158275 η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ w247121 η l
  · simp [w609296, show μ ∉ w247121 η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [w609296, hμ]
theorem w544810 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) :
    w025060 p (∑ l ∈ Λ, w158275 η l) (∑ l ∈ Λ, w158275 η l) = ∑ l ∈ Λ, w025060 p (w158275 η l) (w158275 η l) := by
  have pf : ∀ l ∈ Λ, w727035 p (w158275 η l) := fun l hl => (w516697 (hI l hl)).smul _
  rw [w065309 (w727035.v078602 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [w317289, w065309 (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [w317289, w846068 (h.w821279 l' hl' l hl lt)]
  · exact w846068 (h.w821279 l hl l' hl' lt)
theorem w722576 {U : Set ℝ} (h : w247121 η l ⊆ U) : w158275 η l ≤ w868153 U := fun μ => by
  by_cases hμ : μ ∈ w247121 η l
  · simpa [w609296, w868153, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [w609296, hμ]
theorem w455672 (h : w080701.w478944 p η l) {t : ℝ} (ht : 0 < t) (w038255 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * v489123 η) ≤ 4 * t * w025060 p (w158275 η l) (w158275 η l) ∧
      2 * (η * l) ^ 2 * v489123 η ≤ 8 * t * w025060 p (w158275 η l) (w158275 η l) := by
  have w512593 := h.w512593
  have w285475 : 0 ≤ v489123 η := by linarith [h.w433810.1]
  have w755921 := w011046 h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.w079641])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.w079641]
  rw [w650797 h]
  have low : η / 2 ≤ lo η l ^ 2 * v489123 η := h.w433810.1.trans (le_mul_of_one_le_left w285475 one)
  have err : 2 * (η * l) ^ 2 * v489123 η ≤ 8 * η ^ 2 * (lo η l ^ 2 * v489123 η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) w285475)]
  generalize lo η l ^ 2 * v489123 η = P at low err
  have P0 : 0 ≤ P := by linarith
  have w830093 : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) w512593.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.w173977]
end w397902

variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem w126647 {A B : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 A B)) : ∃ ℒ : Set W.M.F, w062227 ℒ ∧
    (∀ {γ j}, w727035 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, w727035 p γ → w727035 p γ' → j ≤ n → j' ≤ n → w530770 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : w369767 fun ω α => ![A, B] α ω := by
    convert hE.comp (w546029 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, w775305⟩ := S.w500293 two
  have gen : ∀ {γ j} (E : w131897 → ZMod (p ^ n)), w727035 p γ → j ≤ n → Cone (S.w083519 n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => w775305 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem w862273 (hγ : w727035 p γ) (hγ' : w727035 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := w126647 S hE
  obtain ⟨hA, hB, -⟩ := w250976.1 hE
  rw [S.w726535 hγ hγ' hj hA, S.w726535 hγ hγ' hj' hB,
    flat.w593003 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem w144397 (hγ : w727035 p γ) {j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {u : W.M.F}
    (hu : w406324 u) : 0 ≤ w530770 u (S.G γ n j E) :=
  (w398690 (S.w907751 hγ hj) (S.w515524 hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (w044525 _ _)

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
theorem w082672 : w369767 (v908891 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using w695525.w089268 hE 1

theorem w077495 (hγ : w727035 p γ) (hγ' : w727035 p γ') (v) : w470140 S (γ + γ') X Y v = w470140 S γ X Y v ⊞₂ w470140 S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := w250976.1 hE
  simp only [w470140, w027680]
  rw [← w941009, w862273 S hγ hγ' le_rfl m.le_succ (w082672 hE), S.w726535 hγ hγ' le_rfl hX,
    S.w726535 hγ hγ' le_rfl hY]
theorem w687362 (hγ : w727035 p γ) (hγ' : w727035 p γ') (v) : w332852 S (γ + γ') X Y v = w332852 S γ X Y v ⊞₂ w332852 S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := w250976.1 (w082672 hE)
  simp only [w332852, w646496]
  rw [← w941009, w862273 S hγ hγ' le_rfl m.le_succ hE, S.w726535 hγ hγ' le_rfl hS, S.w726535 hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem w143743 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, w369767 E → w704569 E (v908891 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (w470140 S γ X Y v) ∧ P (w332852 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := w250976.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (w250976.1 (w082672 hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨w419159 x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, w419159 (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem w168289 (hγ : w727035 p γ) (v) : v050344 (v908891 X Y) (w470140 S γ X Y v) ∧ v050344 (v908891 X Y) (w332852 S γ X Y v) :=
  w143743 S hE (fun x y hx hy => (w140289 _).1.box x hx y hy)
    (fun _ hj _ w745764 fn => ((S.w907751 hγ hj).eqv.v062926 w745764).mono fn) v
theorem w614058 (hγ : w727035 p γ) {u : W.M.F} (hu : w406324 u) (v) :
    0 ≤ w530770 u (w470140 S γ X Y v) ∧ 0 ≤ w530770 u (w332852 S γ X Y v) :=
  w143743 S hE (P := fun x => 0 ≤ w530770 u x) (fun x y hx hy => (add_nonneg hx hy).trans (w828581 u x y))
    (fun _ hj _ w745764 _ => w144397 S hγ hj w745764 hu) v

theorem w650371 (hγ : w727035 p γ) (hγ' : w727035 p γ') (le : γ ≤ γ') :
    w225675 (v090231 p (w592841 p) (w470140 S γ X Y)) ^ 2 ≤ w530770 (v090231 p (w592841 p) (w470140 S γ X Y)) (v090231 p (w592841 p) (w470140 S γ' X Y)) ∧
    w225675 (v090231 p (w592841 p) (w332852 S γ X Y)) ^ 2 ≤ w530770 (v090231 p (w592841 p) (w332852 S γ X Y)) (v090231 p (w592841 p) (w332852 S γ' X Y)) := by
  have w433116 : w727035 p (γ' - γ) := hγ'.v121055 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine w418864 p (r := w470140 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← w077495 S hE hγ w433116, ← split]
    · exact ((w614058 S hE w433116 ((w448632 (fun v _ => (w168289 S hE hγ v).1) s).w982659 hE.1) v).1).trans_eq
        (w044525 _ _)
  · refine w418864 p (r := w332852 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← w687362 S hE hγ w433116, ← split]
    · exact ((w614058 S hE w433116 ((w448632 (fun v _ => (w168289 S hE hγ v).2) s).w982659 hE.1) v).2).trans_eq
        (w044525 _ _)

theorem w342212 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    w530770 (w704305 S γ X Y s) (w704305 S γ' X Y s) = (8 * m + 5) * w025060 p γ γ' := by
  have w745764 := w695525.w089268 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, w727035 p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.w826114 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, w775305⟩ := w126647 S w745764
  obtain ⟨hA, hY, -⟩ := w250976.1 w745764
  simp only [w704305, w910430]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, w727035 p γ → w530770 z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * w530770 z (S.G γ (m + 1) (m + 1) A) +
        w530770 z (S.G γ (m + 1) (m + 1) Y) + w530770 z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', w044525 _ (S.G γ' _ _ A),
    w044525 _ (S.G γ' _ (m + 1) Y), w044525 _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, w775305 hγ' hγ le_rfl le_rfl, w775305 hγ' hγ le_rfl m.le_succ,
    w044525 (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), w044525 (S.G γ' _ m Y) (S.G γ _ _ A), w775305 hγ hγ' le_rfl le_rfl,
    w775305 hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, w317289 γ' γ]
  push_cast
  ring

theorem w311569 (hγ : w727035 p γ) (s : ZMod p) : w225675 (w704305 S γ X Y s) ^ 2 = (8 * m + 5) * w025060 p γ γ := by
  rw [← w206583, w342212 S hE hγ hγ]
theorem w444880 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    dist (w704305 S γ X Y s) (w704305 S γ' X Y s) ^ 2 = (8 * m + 5) * w629832 p γ γ' := by
  rw [v758105, w311569 S hE hγ, w311569 S hE hγ', w342212 S hE hγ hγ', w978063 hγ.1 hγ'.1]
  ring
theorem w627479 (hγ : w727035 p γ) (hγ' : w727035 p γ') (s : ZMod p) :
    w704305 S (γ + γ') X Y s = w704305 S γ X Y s ⊞₂ w704305 S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : w225675 (w704305 S γ X Y s ⊞₂ w704305 S γ' X Y s) ^ 2 = (8 * m + 5) * w025060 p (γ + γ') (γ + γ') := by
    rw [w909958, w311569 S hE hγ, w311569 S hE hγ', w342212 S hE hγ hγ', w298957 hγ.1 hγ'.1 sum.1,
      w317289 (γ + γ') γ, w317289 (γ + γ') γ', w298957 hγ.1 hγ'.1 hγ.1, w298957 hγ.1 hγ'.1 hγ'.1, w317289 γ' γ]
    ring
  refine w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 ?_) ?_
  · rw [norm, w311569 S hE sum]
  · rw [norm, w342212 S hE sum hγ, w342212 S hE sum hγ', w298957 hγ.1 hγ'.1 sum.1, mul_add]
theorem w433627 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, w727035 p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, w530770 u (w704305 S (f i) X Y s) ≤ w530770 u (w704305 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := w311569 S hE w727035.v665726 s
    rw [w020824, mul_zero, pow_eq_zero_iff two_ne_zero, w196176] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, w087532]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, w727035 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w627479 S hE (hf a (Finset.mem_insert_self a t)) (w727035.v078602 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (w828581 ..)

end w357961.w560388.w265864
