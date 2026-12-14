import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w290845

theorem w425041 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (w088828 : w875373 x = w875373 y) (h : x < y) : w553964 x < w553964 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at w088828 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem w982526 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w214285 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 x = w875373 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem w168669 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w192204 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [w875373]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [w875373]
  rw [w295601 h0 h1, hx, hy, add_zero]

theorem w764085 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w726822 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem w187560 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have := w726822 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply w214285 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.w342915, e, S.const]

theorem w858552 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  constructor <;> simp [w553964, w875373] <;> rfl

theorem w146575 {γ : Γ} (h : w553964 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact w982526 one_ne_zero (by rw [w858552.1]; exact h) h0

theorem w559262 {γ : Γ} (hl : w553964 γ ≤ 0) (ho : w875373 γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (w146575 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (w214285 h0 one_ne_zero (h.trans w858552.1.symm)
        (ho.trans w858552.2.symm)).le

theorem w044133 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : w553964 γ ≤ 0 :=
  (w168669 h0 h).trans w858552.1.le

theorem w005127 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g : F} (h : S.w579066 g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply w146575
  rw [S.size]
  exact (w425041 h0 one_ne_zero ((S.w342915 g).trans w858552.2.symm) h).trans_eq
    w858552.1

theorem w884165 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.w579066 g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply w559262 _ (S.w342915 g)
  rw [← S.size d]
  exact w044133 ((Valuation.ne_zero_iff _).mpr hg) h

theorem w634130 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : K)
    (h : S.w579066 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply w559262 _ (S.const d c)
  rw [S.size d]
  exact w044133 ((Valuation.ne_zero_iff _).mpr hg) h

theorem w657573 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {g : F} (hg : S.w579066 g ≤ 1) (c : K)
    (hc : S.w579066 (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.w579066 (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.w579066 g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (w634130 S d c h1) (w005127 S d hc).le)

theorem w800053 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have w573381 : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr w573381)

theorem w950585 {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ w111896 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem w319037 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (w376741.w083519 D δ a ζ).length,
      (w376741.w083519 D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (w376741.w083519 D δ a ζ).length := by
    simp [w376741.w083519]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [w376741.w083519]

theorem w529593 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ w376741.w982453 D δ a ζ := by
  obtain ⟨hk, w568829⟩ := w319037 D δ a ζ k
  obtain ⟨hi, w070244⟩ := w319037 D δ a ζ i
  rw [← w568829, ← w070244]
  exact w950585 _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem w474262 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : w376741.w897359 D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.w727026 i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [v132842, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem w725254 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (w713276 : ∀ k, a k ≠ 0)
    (hS : ¬ w492574 S a) {i : Fin 4} (hi : S.w579066 (a i) = n746359 S.w579066 a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [w492574, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine w657573 S ?_ c hc d
  rw [w800053 _ (w713276 i), hi]
  exact Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ k)

theorem w005755 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => w376741.w982453 D δ a ζ) (w713276 : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ w492574 (C.S x) a)
    {i : Fin 4} (hi : (C.S x).w579066 (a i) = n746359 (C.S x).w579066 a) :
    (C.S y).w579066 (a i) = n746359 (C.S y).w579066 a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).w579066 (a k) ≤ (C.S y).w579066 (a i) := by
    intro k
    rw [← w800053 _ (w713276 i)]
    by_cases hki : k = i
    · rw [hki, div_self (w713276 i), Valuation.map_one]
    apply w884165 (C.S y) d'
    exact ((hg _ (w529593 D _ a ζ hki)).2.2).mp
      (w725254 (C.S x) a w713276 hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).w579066 (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem w788554 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => w982453 D δ a ζ)
    (hC : Core C) (ha : w897359 D a) (hB : v929462 D a ⊆ B) : ∃ x, w492574 (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).w579066 (a k)
  have hP : ∀ x, (C.S x).w579066 (a i) = n746359 (C.S x).w579066 a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact w005755 a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (w474262 ha hj.symm)
  have hle := w725254 (C.S x) a ha.ne (hno x) (hP x) d j
  rw [w800053 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem w800627 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem w502931 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine w192204 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [w875373]
  rw [w800627 h1, hy, neg_zero]

theorem w460634 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [w875373]
    rfl
  | succ n ih => rw [pow_succ]; exact w192204 ih hx

theorem w024182 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, w875373 (f i) = 0) : w875373 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show w875373 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [w875373]
  | insert b s hb ih => rw [Finset.sup_insert]; exact w764085 (h b) ih

theorem w569083 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, w875373 (w g) = 0)
    (a : Fin 4 → F) :
    w875373 (w211410 D w δ a) = 0 ∧ w875373 (w359541 D w δ a) = 0 ∧ w875373 (w130820 D w δ a) = 0 ∧
      w875373 (w153357 D w a) = 0 ∧ w875373 (f670928 D w a) = 0 ∧ w875373 (w544947 D w δ a 2) = 0 ∧
      w875373 (w874362 D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, w875373 (n746359 w b) = 0 := fun b =>
    w024182 _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, w875373 (f670928 D w b) = 0 := fun b =>
    w502931 (w024182 _ _ fun q => hw _) (w460634 (hA b) _)
  have hnn : w875373 (o153732 D w a) = 0 :=
    w502931 (w764085 (hw _) (hw _)) (w460634 (hA a) _)
  have hem : w875373 (e721402 w a) = 0 := w502931 (w764085 (hw _) (hw _)) (hA a)
  have hnb : w875373 (o097893 w a) = 0 := w502931 (hw _) (w460634 (hA a) _)
  have hmn : ∀ k, w875373 (w544947 D w δ a k) = 0 := fun k =>
    w502931 (hw _) (w460634 (hA a) _)
  have hjm : w875373 (w874362 D w δ a) = 0 := w024182 _ _ hmn
  have hpos : w875373 (p531163 D w a) = 0 := by
    unfold p531163
    refine w502931 (w192204 (w460634 (hep a) _)
      (w460634 hnb _)) (w192204 (w460634 hem _) (w764085 hnb ?_))
    exact w192204 (hw _) (w460634 hem _)
  have hz2 : w875373 (w211410 D w δ a) = 0 := by
    unfold w211410
    refine w764085 (w764085 (w460634 (w192204 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact w460634 (hw _) _
    · simp [w875373]
  have w247376 : ∀ b : Fin 4 → F, w875373 (w743370 D w δ b) = 0 := fun b => by
    unfold w743370
    refine w192204 (hA b) ?_
    split_ifs <;> exact hw _
  have w595813 : w875373 (w130820 D w δ a) = 0 := w024182 _ _ fun k => w247376 _
  refine ⟨hz2, ?_, w595813, w502931 (hw _) (w460634 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold w359541
  split_ifs
  · exact w192204 hnn (hep a)
  · exact w595813

theorem w423931 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, w875373 (w g) = 0) :
    w875373 (w486531 D w δ a ζ) = 0 ∧ w875373 (v676901 D w δ a ζ) = 0 := by
  have P := w569083 D w δ hw
  constructor
  · unfold w486531
    split_ifs with h1 h2
    · exact (P _).1
    · exact w460634 (w764085 (w192204 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (w460634 (P _).2.2.2.2.2.1 _)) _
    · exact w460634 (w764085 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold v676901
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem w231395 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 y ≤ w875373 x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem w587862 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (w085608 : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, w085608 x ≠ 0 ∧ w875373 (w085608 x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ w553964 (fd x d) = w553964 (w085608 x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → w875373 (fd e.1 e.2) < 0 →
      w553964 (fd e.1 e.2) < w553964 (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ w875373 (fd x d)) :
    ∃ x₀, ∀ x, w085608 x ≤ w085608 x₀ ∧ ∀ d, fd x d ≤ w085608 x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => w553964 (w085608 x))
  have w029106 : ∀ x, w085608 x ≤ w085608 x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (w982526 (h0 x₀).1 h (h0 x).1).le
    · exact (w214285 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨w029106 x, fun d => ?_⟩⟩
  have hle : w553964 (fd x d) ≤ w553964 (w085608 x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (w982526 (h0 x₀).1 h (hd x d).1).le
  · have w088828 : 0 ≤ w875373 (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', w681963⟩ := hE
        by_contra hneg
        have h1 : w553964 (fd x d) < w553964 (fd e'.1 e'.2) := he ⟨x, d⟩ e' w681963 (not_le.mp hneg)
        have h2 : w553964 (fd e'.1 e'.2) ≤ w553964 (w085608 x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' w681963 => hE ⟨e', w681963⟩
    exact w231395 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact w088828)

theorem w706649 {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : w875373 (w' g) = -w875373 (w g))
    (hl : w553964 (w' g) = w553964 (w g) - len * w875373 (w g)) :
    (x' = 0 ↔ x = 0) ∧ w875373 x' = -w875373 x ∧ w553964 x' = w553964 x - len * w875373 x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem w869297 (hM : w156162) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => w982453 D δ a ζ) (hz : ζ ^ 8 = -1) (ha : w897359 D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((w486531 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        w486531 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      w875373 (w486531 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -w875373 (w486531 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      w553964 (w486531 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        w553964 (w486531 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * w875373 (w486531 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((v676901 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      w875373 (v676901 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -w875373 (v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      w553964 (v676901 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        w553964 (v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * w875373 (v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := w726822 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, w860464⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, w706649 h1 w860464 (hg g1 hg1).1 (hg g1 hg1).2.1,
    w706649 h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem w444200 (hF : w825791) (hE : w883844) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : w897359 D a) (hm : w103961 K a) (hB : v929462 D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ w875373 (w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ w875373 (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', w681963⟩ => hd e' w681963
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem w084009 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ w982453 D δ a ζ := by
  have hlen : 0 < (w083519 D δ a ζ).length := by simp [w083519]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [w083519]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem w708761 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => w982453 D δ a ζ) (x : C.V) :
    (C.S x).w579066 2 = (C.S C.root).w579066 2 := by
  have := w726822 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← w187560 (C.S c) d', ← w187560 (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (w084009 D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), w875373 ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply w214285 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem w729875 {γ : Γ} (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ w875373 X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at w088828
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem w103171 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (w424931 : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => w424931 _ d _ d' hb he,
        fun hc => w424931 _ d' _ d hc (C.symm _ _ he)⟩
  have w432456 : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp w432456


theorem w119037 : w816542 := by
  intro w635249 w761690 w890142 w736018 w825991 w546358 K F _ _ _ _ _ D a z B C hz ha w779270 hB w359813
  have hCF : CharZero F := w726822 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := w587862 C
    (fun x => w486531 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z))
    (fun x d => w486531 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(w635249 K F D (C.S x) a z 1 hz ha).1,
      (w423931 D (C.S x).w579066 (C.S x).δ0 a _ (C.S x).w342915).1⟩)
    (fun x d => ⟨((w635249 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((w635249 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := w869297 w546358 a _ C hz' ha e e' h
      have w444464 : ((w875373 (w486531 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen w444464
      linarith)
    (fun x d h => (w444200 w736018 w825991 a z C hz ha w779270 hB x d h).1)
  obtain ⟨X, w966046, w441080, hX2⟩ := w729875 (w635249 K F D (C.S x₀) a z 1 hz ha).1
    (w423931 D (C.S x₀).w579066 (C.S x₀).δ0 a _ (C.S x₀).w342915).1
  have w259668 : ∀ x, v475981 (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨w966046, w441080, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨w790841, hxm⟩ := w788554 a (algebraMap K F z) C w359813 ha hB
  obtain ⟨T, w954161⟩ : ∃ T, T = (C.S C.root).w579066 2 * X := ⟨_, rfl⟩
  have w376289 : (C.S C.root).w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w404670 : T ≠ 0 := by rw [w954161]; exact mul_ne_zero w376289 w966046
  have w345523 : w875373 T = 0 := by rw [w954161]; exact w192204 ((C.S C.root).w342915 2) w441080
  have w318454 : ∀ x, (C.S x).w579066 2 * X = T := fun x => by rw [w954161, w708761 a _ C x]
  have w416322 : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [w187560 (C.S x) d, w318454]
  have w860104 : ∀ x, w875373 (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (w423931 D (C.S x).w579066 (C.S x).δ0 a _ (C.S x).w342915).2
  have hN : ∀ x d, w553964 (max (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      w553964 (max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := w761690 K F D (C.S x) a z X hz ha (w259668 x) d
    rw [w318454 x] at this
    exact this
  have w731517 : ∀ x, max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w404670) (le_max_right _ _))
  have w925242 : ∀ x d, max (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w404670) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := w587862 C
    (fun x => max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨w731517 x, w764085 (w860104 x) w345523⟩)
    (fun x d => ⟨w925242 x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, w333658, -, hl⟩ := w869297 w546358 a _ C hz' ha e e' h
      rcases max_choice (v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have w713276 : v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [w875373] at hneg
        have hne' : v676901 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => w713276 (w333658.mp h0)
        have w444464 : ((w875373 (v676901 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen w444464
        refine lt_of_lt_of_le ?_ (w168669 hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, w345523] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (w444200 w736018 w825991 a z C hz ha w779270 hB x d h).2
      · rw [hm, w345523])
  have hTop : ∀ x, v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : v676901 D (C.S x₁).w579066 (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (v676901 D (C.S x₁).w579066 (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have w217363 : ∀ x, T < v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) →
          max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T =
            max (v676901 D (C.S x₁).w579066 (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ w492574 (C.S x) a ∧ ∀ d, v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T =
            v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine w890142 K F D (C.S x) a z X hz ha (w259668 x) (by rw [w318454 x]; exact hlt) (fun d => ?_)
        calc v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (v676901 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (v676901 D (C.S x₁).w579066 (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have w264725 := w103171 C
        (fun x => T < v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) ∧
          max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T =
            max (v676901 D (C.S x₁).w579066 (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, w264725⟩ := w217363 x hP.1 hP.2
          obtain ⟨len, hlen, -, w333658, w088828, hl⟩ :=
            w869297 w546358 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at w333658 w088828 hl
          have hed := w264725 d
          have w558527 : v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have w278936 : w875373 (v676901 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [w088828, hed, w860104 x, neg_zero]
          have hl' : w553964 (v676901 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              w553964 (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, w860104 x]; simp
          have hne' : v676901 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact w558527 (hed ▸ w333658.mp h0)
          have hlt' : T < v676901 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            w982526 hne' (by
              rw [hl']; exact w425041 w404670 w558527 (by rw [w345523, w860104 x]) hP.1) w404670
          have w866049 : w553964 (max (v676901 D (C.S y).w579066 (C.S y).δ0 a (algebraMap K F z)) T) =
              w553964 (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have w883682 : max (v676901 D (C.S y).w579066 (C.S y).δ0 a (algebraMap K F z)) T =
              max (v676901 D (C.S x).w579066 (C.S x).δ0 a (algebraMap K F z)) T :=
            w214285 (w731517 y) (w731517 x) (by rw [w866049, max_eq_left hP.1.le])
              (by rw [w764085 (w860104 y) w345523, w764085 (w860104 x) w345523])
          refine ⟨?_, w883682.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at w883682
          exact absurd w883682 (ne_of_lt hP.1))
      exact (w217363 w790841 (w264725 w790841).1 (w264725 w790841).2).1 hxm
  refine ⟨⟨w790841, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨w259668 x₀, hX2.symm, by rw [w318454 x₀]; exact (hTop x₀).1,
      fun d => by rw [w416322 x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨w259668 x, hx, by rw [w318454 x]; exact (hTop x).1, fun d => by rw [w416322 x d]; exact (hTop x).2 d⟩

end w290845

theorem w290845 : w816542 := by
  exact w290845.w119037

end w439130.w376741
