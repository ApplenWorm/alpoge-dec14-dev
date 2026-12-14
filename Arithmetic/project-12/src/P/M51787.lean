import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w869680

variable {F : Type} [Field F]

def w463224 (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma w886766 {L : List F} {B : ℕ} {g : F} (hg : g ∈ w463224 L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma w202658 {L : List F} {B B' : ℕ} (h : B ≤ B') : w463224 L B ⊆ w463224 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma w915819 {L : List F} {B : ℕ} (h : B ≤ 400) : w463224 L B ⊆ w111896 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma w350893 (L : List F) : (1 : F) ∈ w463224 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma w150479 {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ w463224 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma w046256 {L : List F} {w971503 w643057 : ℕ} {g h : F} (hg : g ∈ w463224 L w971503) (hh : h ∈ w463224 L w643057) :
    g * h ∈ w463224 L (w971503 + w643057) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma w976245 {L : List F} {B : ℕ} {g : F} (hg : g ∈ w463224 L B) : g⁻¹ ∈ w463224 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ w463224 L B, x = w g ∧ x' = w' g

def w580312 : Prop := ∀ g ∈ w111896 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma w673854 {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, w202658 h hg, rfl, rfl⟩

lemma w218859 : R L w w' 0 1 1 := Or.inr ⟨1, w350893 L, by simp, by simp⟩

lemma w916841 {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, w150479 hx h0, rfl, rfl⟩

lemma v808235 {w971503 w643057 : ℕ} {x x' y y' : Γ} (hx : R L w w' w971503 x x') (hy : R L w w' w643057 y y') :
    R L w w' (w971503 + w643057) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, w046256 hg hh, by simp, by simp⟩

lemma w646333 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, w976245 hg, by simp, by simp⟩

lemma w353745 {w971503 w643057 : ℕ} {x x' y y' : Γ} (hx : R L w w' w971503 x x') (hy : R L w w' w643057 y y') :
    R L w w' (w971503 + w643057) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact v808235 hx (w646333 hy)

lemma w791815 {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (w218859 : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact v808235 ih hx

lemma w779143 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [w886766 hg]

lemma w998467 (hA : w580312 L w w') {w971503 w643057 : ℕ} (hB : w971503 + w643057 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' w971503 x x') (hy : R L w w' w643057 y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [w886766 hg]
  have h0 := w886766 hh
  have key := hA (g * h⁻¹) (w915819 hB (w046256 hg (w976245 hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma w896455 (hA : w580312 L w w') {w971503 w643057 : ℕ} (hB : w971503 + w643057 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' w971503 x x') (hy : R L w w' w643057 y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, w998467 hA (by omega) hy hx]

lemma w282092 (hA : w580312 L w w') {w971503 w643057 : ℕ} (hB : w971503 + w643057 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' w971503 x x') (hy : R L w w' w643057 y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, w998467 hA hB hx hy, w998467 hA (by omega) hy hx]

lemma w474786 {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma w527353 (hA : w580312 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  w474786 (w998467 hA hB hx hy) hx hy

lemma w364282 (hA : w580312 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((w998467 hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((w998467 hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma w881402 (hA : w580312 L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (w998467 hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma w490845 {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma w918935 {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact v808235 (v808235 (v808235 (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma v671275 {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section w488053

variable {K : Type} [Field K] [Algebra K F]

def w161820 (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ v407895 D (v i / v j) ∈ L ∧ w403562 D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma w161820.comp {v : Fin 4 → F} (w573381 : w161820 D δ L v) (f : Fin 4 → Fin 4) : w161820 D δ L (v ∘ f) :=
  fun i j k => w573381 (f i) (f j) (f k)

lemma w161820.w694462 {v : Fin 4 → F} (w573381 : w161820 D δ L v) (i : Fin 3) : w161820 D δ L (w694462 i v) :=
  w573381.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma w623313 (v : Fin 4 → F) : w023256 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma w161820.w023256 {v : Fin 4 → F} (w573381 : w161820 D δ L v) : w161820 D δ L (w023256 v) := by
  rw [w623313]; exact w573381.comp _

variable (hA : w580312 L w w') {v : Fin 4 → F} (w573381 : w161820 D δ L v)
include hA w573381

lemma w278785 : R L w w' 1 (n746359 w v) (n746359 w' v) := by
  unfold n746359; exact w881402 hA (by norm_num) _ _ fun i => w916841 (w573381 i i i).1

lemma w922769 (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact w673854 (by norm_num) (w353745 (v808235 (v808235 (w916841 (w573381 i j i).1) (w916841 (w573381 j i i).1))
    (w791815 7 (w916841 (w573381 i j i).2.2.1))) (w791815 2 (w278785 hA w573381)))

lemma w542080 : R L w w' 11 (f670928 D w v) (f670928 D w' v) := by
  unfold f670928; exact w881402 hA (by norm_num) _ _ fun c => w922769 hA w573381 c.1 c.2

lemma w208695 : R L w w' 11 (o153732 D w v) (o153732 D w' v) := by
  unfold o153732; exact w527353 hA (by norm_num) (w922769 hA w573381 0 1) (w922769 hA w573381 2 3)

lemma w285600 : R L w w' 15 (w648164 D w δ v) (w648164 D w' δ v) := by
  unfold w648164; simp only [map_mul, map_pow, map_prod]
  exact w673854 (by norm_num) (w353745 (v808235 (w918935 _ _ fun i => w916841 (w573381 i i i).1)
    (w791815 7 (w916841 (w573381 1 2 3).2.2.2))) (w791815 4 (w278785 hA w573381)))

lemma w983304 : R L w w' 2 (v081207 w v) (v081207 w' v) := by
  unfold v081207
  exact w673854 (by norm_num) (w353745 (w364282 hA (by norm_num)
    (w527353 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w916841 (w573381 1 1 1).1))
    (w527353 hA (by norm_num) (w916841 (w573381 2 2 2).1) (w916841 (w573381 3 3 3).1))) (w278785 hA w573381))

lemma w752718 : w623087 D w v ↔ w623087 D w' v := by
  unfold w623087
  rw [w896455 hA (by norm_num) (w208695 hA w573381) (w542080 hA w573381),
    w896455 hA (by norm_num) (w916841 (w573381 0 1 0).2.1) (w916841 (w573381 1 1 1).1),
    w896455 hA (by norm_num) (w916841 (w573381 0 1 0).2.1) (w916841 (w573381 3 3 3).1)]

lemma w742843 (hj : w793085 D δ v ∈ L) : R L w w' 15 (w541482 D w δ v) (w541482 D w' δ v) := by
  unfold w541482
  refine w490845 (w752718 hA w573381) ?_ (w490845 (w282092 hA (by norm_num) (w916841 (w573381 0 0 0).1)
    (w278785 hA w573381)) (w285600 hA w573381) (w285600 hA w573381.w023256))
  simp only [map_mul, map_pow, map_prod]
  exact w673854 (by norm_num) (v808235 (v808235 (w918935 _ _ fun i => w916841 (w573381 i i i).1)
    (w791815 7 (w916841 hj))) (w791815 3 (w278785 hA w573381)))

end w488053

lemma w059870 {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 w560602 w747348 w583709 w462446 w810668 : Γ}
    (r1 : R L w w' B a1 w747348) (r2 : R L w w' B a2 w583709) (w080042 : R L w w' B a3 w462446)
    (w773159 : R L w w' B w560602 w810668) (h12 : a1 ≤ a2 ↔ w747348 ≤ w583709) (w341115 : a3 ≤ w560602 ↔ w462446 ≤ w810668)
    (h13 : a1 ≤ a3 ↔ w747348 ≤ w462446) (w428469 : a1 ≤ w560602 ↔ w747348 ≤ w810668) (h23 : a2 ≤ a3 ↔ w583709 ≤ w462446)
    (w777271 : a2 ≤ w560602 ↔ w583709 ≤ w810668) :
    R L w w' B (max (max a1 a2) (max a3 w560602)) (max (max w747348 w583709) (max w462446 w810668)) := by
  refine w474786 ?_ (w474786 h12 r1 r2) (w474786 w341115 w080042 w773159)
  have w824796 : (max a1 a2 = a2 ∧ max w747348 w583709 = w583709) ∨ (max a1 a2 = a1 ∧ max w747348 w583709 = w747348) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have w178095 : (max a3 w560602 = w560602 ∧ max w462446 w810668 = w810668) ∨ (max a3 w560602 = a3 ∧ max w462446 w810668 = w462446) := by
    by_cases c : a3 ≤ w560602
    · exact Or.inl ⟨max_eq_right c, max_eq_right (w341115.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (w341115.mpr h))⟩
  rcases w824796 with ⟨h1, w860464⟩ | ⟨h1, w860464⟩ <;> rcases w178095 with ⟨h3, w977972⟩ | ⟨h3, w977972⟩ <;>
    rw [h1, w860464, h3, w977972] <;> assumption

lemma w552405 (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma w722001 (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases w513829 : J = 0
  · subst w513829; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 w513829)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [w513829]

lemma w161546 (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma w069267 (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section w675371

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : w580312 L w w')
include hA

lemma w155860 {v : Fin 4 → F} (w573381 : w161820 D δ L v) (hj : w793085 D δ v ∈ L) :
    R L w w' 322 (w450672 D w δ v) (w450672 D w' δ v) := by
  have hE := w542080 hA w573381
  have hN := w208695 hA w573381
  have hS := w983304 hA w573381
  have w513829 := w742843 hA w573381 hj
  have hT := w353745 (w916841 (w := w) (w' := w') (w573381 0 1 0).2.1) (w278785 hA w573381)
  have hB := w353745 (v808235 (w791815 7 hT) (w791815 2 hE)) (w791815 5 hS)
  have hSE := v808235 hS hE
  have hQ := w353745 (v808235 (w791815 49 hT) (w791815 8 hE)) (w791815 41 hS)
  unfold w450672
  refine w059870 (w673854 (by norm_num) (w791815 7 (v808235 hE hN))) (w673854 (by norm_num) (w791815 7 hB))
    (w673854 (by norm_num) (v808235 (w791815 6 hSE) (w791815 8 w513829))) (w673854 (by norm_num) (w791815 14 w513829))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [w069267, w069267]; exact w998467 hA (by norm_num) (v808235 hE hN) hB
  · rw [w722001, w722001]; exact or_congr (w779143 w513829) (w998467 hA (by norm_num) hSE w513829)
  · exact w998467 hA (by norm_num) (w791815 7 (v808235 hE hN)) (v808235 (w791815 6 hSE) (w791815 8 w513829))
  · exact w998467 hA (by norm_num) (w791815 7 (v808235 hE hN)) (w791815 14 w513829)
  · rw [w552405, w552405]; exact w998467 hA (by norm_num) hQ (w791815 8 w513829)
  · rw [w161546, w161546]; exact w998467 hA (by norm_num) hB (w791815 2 w513829)

lemma w965331 {u : Fin 4 → F} (w573381 : w161820 D δ L u) : w381277 D w u ↔ w381277 D w' u := by
  unfold w381277
  exact exists_congr fun i => w896455 hA (by norm_num) (w208695 hA (w573381.w694462 i)) (w542080 hA w573381)

lemma w421464 {u : Fin 4 → F} (w573381 : w161820 D δ L u) (hj : ∀ i, w793085 D δ (w694462 i u) ∈ L) :
    R L w w' 322 (w492462 D w δ u) (w492462 D w' δ u) := by
  unfold w492462
  by_cases h : w381277 D w u
  · have h' := (w965331 hA w573381).mp h
    rw [dif_pos h, dif_pos h',
      v671275 (fun i => w896455 hA (by norm_num) (w208695 hA (w573381.w694462 i)) (w542080 hA w573381)) h h']
    exact w155860 hA (w573381.w694462 _) (hj _)
  · have h' : ¬ w381277 D w' u := fun h' => h ((w965331 hA w573381).mpr h')
    rw [dif_neg h, dif_neg h']
    exact w673854 (by norm_num) (w791815 14 (w527353 hA (by norm_num)
      (w673854 (by norm_num : 11 ≤ 15) (w542080 hA w573381))
      (w881402 hA (by norm_num) _ _ fun k => w285600 hA (w573381.comp (Equiv.swap 0 k)))))

lemma w530804 {v : Fin 4 → F} (w573381 : w161820 D δ L v) (E : F) :
    w293445 D w δ q v E ↔ w293445 D w' δ q v E := by
  have h2 : ∀ i, (w623087 D w (w694462 i v) ↔ w623087 D w' (w694462 i v)) :=
    fun i => w752718 hA (w573381.w694462 i)
  unfold w293445
  rw [w752718 hA w573381, w282092 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w278785 hA w573381),
    w896455 hA (by norm_num) (w916841 (w573381 0 0 0).1) (w278785 hA w573381),
    w282092 hA (by norm_num) (w916841 (w573381 2 2 2).1) (w278785 hA w573381),
    w282092 hA (by norm_num) (w916841 (w573381 3 3 3).1) (w278785 hA w573381)]
  simp only [h2]

omit hA in
lemma w697391 {v : Fin 4 → F} (w573381 : w161820 D δ L v) {E : F} (hE : w293445 D w δ q v E)
    (hm : ∀ x ∈ v139093 D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact w673854 (by norm_num) (w353745 (w916841 (hm _ (by simp [v139093]))) (w916841 (w573381 0 0 0).1))
  · simp only [map_div₀]
    exact w673854 (by norm_num) (w353745 (w916841 (hm _ (by simp [v139093]))) (w916841 (w573381 0 0 0).1))
  · exact w673854 (by norm_num) (w916841 (hm _ (by simp [v139093])))

omit hA in
lemma w068117 {v : Fin 4 → F} (w573381 : w161820 D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (v885041 w v E) (v885041 w' v E) := by
  unfold v885041; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact w673854 (by norm_num) (w791815 7 (w353745 (v808235 (w791815 2 (w918935 _ _ fun i =>
    w916841 (w573381 i i i).1)) (w791815 7 hE)) (w916841 (w573381 0 0 0).1)))

end w675371

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma w092623 (w : Valuation F Γ) {v : Fin 4 → F} (w961853 : ∀ i, v i ≠ 0) : n746359 w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ n746359 w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (w961853 0) (le_zero_iff.mp this)

lemma w532916 (w : Valuation F Γ) {v : Fin 4 → F} (w961853 : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : f670928 D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : v407895 D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (w961853 i) (w961853 j))
    refine div_ne_zero ?_ (pow_ne_zero _ (w092623 w w961853))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (w961853 i) (w961853 j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma w183691 (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) : w492462 D w δ u ≠ 0 := by
  unfold w492462
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have w961853 : ∀ i, w694462 h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (w694462 h.choose u i / w694462 h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.w727026
      exact ⟨s i, s j, by simpa [w694462, s] using hij⟩
    have w254759 : w694462 h.choose u 0 + w694462 h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (w694462 h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (w961853 i))
    have hS : v081207 w (w694462 h.choose u) ≠ 0 := by
      unfold v081207
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (w092623 w w961853)
    have hX : ((w (w694462 h.choose u 0 + w694462 h.choose u 1) / n746359 w (w694462 h.choose u)) ^ 7 *
        f670928 D w (w694462 h.choose u) ^ 2 / v081207 w (w694462 h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr w254759) (w092623 w w961853))) (pow_ne_zero _ (w532916 w w961853 hm)))
        (pow_ne_zero _ hS))
    unfold w450672
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (w532916 w hu.ne hu.w727026))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma w428706 (u : Fin 4 → F) : w161820 D δ (w083519 D δ u) u := by
  intro i j k
  unfold w083519
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma w826639 (u : Fin 4 → F) (i : Fin 3) : w793085 D δ (w694462 i u) ∈ w083519 D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => w793085 D δ (w694462 i u)) i)

lemma w183552 (L M : List F) : w111896 400 L ⊆ w111896 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section w738162

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev w805600 (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  w083519 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => v139093 D δ q (u ∘ σ)

lemma w873725 {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : w580312 (w805600 D δ q u) w w') (k : Fin 4) :
    (w733006 D w δ q u k = 0 ∧ w733006 D w' δ q u k = 0) ∨
      ∃ g ∈ w606219 D δ q u, w733006 D w δ q u k = w g ∧ w733006 D w' δ q u k = w' g := by
  have w573381 : w161820 D δ (w805600 D δ q u) u := fun i j k =>
    let h := w428706 (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ v139093 D δ q (u ∘ σ), x ∈ w805600 D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ w293445 D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ w293445 D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (w530804 hA (w573381.comp c.1) c.2)
  have hR : R (w805600 D δ q u) w w' 161 (w733006 D w δ q u k) (w733006 D w' δ q u k) := by
    unfold w733006
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ w293445 D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← v671275 hP h h']
      exact w068117 (w573381.comp _) (w697391 (w573381.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, w915819 (by norm_num) hg, h1, h2⟩

end w738162

end w869680

open w869680 in
theorem w869680 : w156162 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, w183552 _ _, fun hA k => w873725 hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (w421464 (L := w083519 D δ u) hA (w428706 u) (w826639 u)).resolve_left
    fun h => w183691 w hu h.1
  exact ⟨g, w915819 (by norm_num) hg, h1, h2⟩

end w439130.w559789
