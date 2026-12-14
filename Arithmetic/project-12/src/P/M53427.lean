import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w335994

theorem w042134 {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : w553964 γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem w337596 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ ≤ 0) (ho : w875373 γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem w994737 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) {g : F} (hg : S.w579066 g ≤ 1)
    (hc : ∀ c : K, ¬ S.w579066 (g - algebraMap K F c) < 1) : ∃ d, 0 < w875373 (S.w d g) := by
  by_contra w713276
  simp only [not_exists, not_lt] at w713276
  have w586492 : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => w875373 (S.w d g)).Finite := S.fin g
  have w264725 : ∀ d, w875373 (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => w713276 d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    w337596 ((S.w d).ne_zero_iff.mpr w586492)
      (by rw [S.size]; exact w042134 ((S.w579066).ne_zero_iff.mpr w586492) hg) (w264725 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem w615454 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hm : w492574 u S) :
    ∃ i j d, S.w579066 (u i) = n746359 S.w579066 u ∧ 0 < w875373 (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have w615437 : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.w579066 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr w615437)), hi]
    exact Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := w994737 S hle hc
  exact ⟨i, j, d, hi, hd⟩

def w658122 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem w641135 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    n746359 w (v ∘ ρ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem w126806 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : o153732 D w (v ∘ w658122) = o153732 D w v := by
  unfold o153732 pp
  rw [w641135]
  simp [w658122, swap_apply_of_ne_of_ne, max_comm]

theorem v760076 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : o153732 D w (w694462 i u) < f670928 D w u)
    (w254759 : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), o153732 D w (u ∘ σ) < f670928 D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have w007372 : o153732 D w (u ∘ τ) < f670928 D w u := hz
  have w264725 : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨w450000, w532320⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, w007372, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := w264725 k
      fin_cases m <;> simp [a, b, w254759.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := w264725 k
      have w462446 : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, w462446, w254759.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (w254759.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := w264725 w450000
      fin_cases m
      · exact absurd w532320 a
      · exact absurd w532320 a1
      · exact w532320
      · exact h23.mpr w532320
    refine ⟨τ * w658122, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * w658122) = (u ∘ τ) ∘ w658122 := rfl
      rw [this, w126806]
      exact w007372
    · ext k
      obtain ⟨m, rfl⟩ := w264725 k
      have e0 : (τ * w658122) 0 = τ 2 := by
        show τ (w658122 0) = τ 2
        rw [show w658122 0 = 2 by decide]
      have e1 : (τ * w658122) 1 = τ 3 := by
        show τ (w658122 1) = τ 3
        rw [show w658122 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def w139049 : Prop := v783589 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → w830753 u S q I →
  w492574 u S → (∀ d, f670928 D (S.w d) u ≤ f670928 D S.w579066 u) → w381277 D S.w579066 u

def w208514 : Prop := v783589 fun {_ _} _ _ _ {D} u S _ q => ∀ I, w830753 u S q I → w492574 u S →
  (∀ d, f670928 D (S.w d) u ≤ f670928 D S.w579066 u) → ∀ i : Fin 3, o153732 D S.w579066 (w694462 i u) < f670928 D S.w579066 u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem w708520 (h1 : w139049) (h2 : w208514) : w924343 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb w029106 hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb w029106 hf I hT hM hE i hi
  exact v760076 D S.w579066 u I hI i hi a b

def w192698 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : v895175 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ w897359 D u ∧ (∃ t, w198150 S t) ∧ w702175 S.w579066 S.δ0 q0 ∧ (∀ d, w702175 (S.w d) (S.δ d) (q d)) ∧
    w830753 u S q I ∧ w492574 u S ∧ ∀ d, f670928 D (S.w d) u ≤ f670928 D S.w579066 u

theorem w210832 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [w641135]
  rfl

theorem w847387 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : f670928 D w (v ∘ ρ) = f670928 D w v := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w210832]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [w210832] using this

theorem w962355 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w407444 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : v407895 D (v j / v i) = -v407895 D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact w962355 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem w748902 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : o153732 D w (v ∘ swap 0 1) = o153732 D w v := by
  unfold o153732
  rw [w210832, w210832, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, w407444 D w v 1 0]

theorem w444334 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a * b) = w553964 a + w553964 b ∧ w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem w409183 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem w811794 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    w553964 (a ^ n) = n * w553964 a ∧ w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simpa using w409183
  | succ n ih =>
    rw [pow_succ, (w444334 (pow_ne_zero n ha) ha).1,
      (w444334 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w219211 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w755193 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : w875373 γ = 0) : w553964 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem w022077 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : w897359 D u) (σ : Perm (Fin 4)) :
    w897359 D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  w727026 := by
    obtain ⟨i, j, h⟩ := hs.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w054707 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} (h : w492574 u S)
    (σ : Perm (Fin 4)) : w492574 (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [w641135]
    simpa using hi
  · simpa using hc

theorem w550649 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    v885041 w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold v885041
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem w101376 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : v885041 w v X ≤ v885041 w v Y := by
  rw [w550649, w550649]
  gcongr

theorem w642525 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : v885041 w (u ∘ a) X = v885041 w (u ∘ b) X := by
  unfold v885041
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem w145227 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (w047883 : v652425) (w070485 : w558669)
    (hs : w897359 D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : v090508 2 w δ)
    (hf : w702175 w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    w733006 D w δ q (u ∘ σ) k ≤ max (w733006 D w δ q u (σ k)) (w 2 ^ 49 * w492462 D w δ u) ∧
      (w 2 ^ 49 * w492462 D w δ u < w733006 D w δ q u (σ k) →
        w733006 D w δ q (u ∘ σ) k = w733006 D w δ q u (σ k)) := by
  obtain ⟨w984677, -⟩ := w070485 K F D (u ∘ σ) (w022077 hs σ) w δ q hw ha hf
  obtain ⟨w536068, -⟩ := w070485 K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ w293445 D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := w984677 k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ w293445 D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := w536068 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold w733006
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, w570428⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 w570428 ⊢
  obtain ⟨-, hN2⟩ := w070485 K F D (u ∘ b.1) (w022077 hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 w570428).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(w047883 K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : v885041 w ((u ∘ σ) ∘ a.1) a.2 = v885041 w (u ∘ b.1) a.2 :=
    w642525 w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((w101376 w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (w101376 w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (w101376 w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [w550649, w550649, hab]

theorem w376705 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (σ : Perm (Fin 4)) :
    w192698 (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, w029106, hf, ⟨w948087, hT⟩, hM, hE⟩ := hS
  have w047883 : v652425 := hL.2.1
  have w833363 : v108580 := hL.2.2.1
  have w070485 : w558669 := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.w579066 2 < 1 := by simpa using S.small
  have w337848 : w553964 (S.w579066 2) < 0 :=
    w755193 ((S.w579066).ne_zero_iff.mpr h2) hw0 (S.w342915 2)
  have w066682 : ∀ d, w553964 (S.w d 2) < 0 := fun d => by rw [S.size]; exact w337848
  have w721472 : ∀ d, S.w d 2 < 1 := fun d =>
    w219211 one_ne_zero (by rw [w409183.1]; exact w066682 d)
  have w088828 : ∀ d, w875373 (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have w587595 := w047883 K F D u hs S.w579066 S.δ0 q0 hw0 S.w121116 w029106
  have w759413 : ∀ d, _ := fun d => w047883 K F D u hs (S.w d) (S.δ d) (q d) (w721472 d) (S.ap d) (hf d)
  refine ⟨hL, w022077 hs σ, hb, w029106, hf, ⟨?_, ?_⟩, w054707 hM σ, ?_⟩
  · intro d
    show w875373 (w492462 D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(w759413 d).2.1 σ]
    exact w948087 d
  · intro k d
    rw [w587595.2.1 σ]
    have hR : w492462 D S.w579066 S.δ0 u ≠ 0 := w587595.1
    have w528665 : w492462 D (S.w d) (S.δ d) u ≠ 0 := (w759413 d).1
    have w682118 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := w444334 (pow_ne_zero 49 w682118) w528665
    have hp := w811794 w682118 49
    have hla : w553964 (S.w d 2 ^ 49 * w492462 D (S.w d) (S.δ d) u) < w553964 (w492462 D S.w579066 S.δ0 u) := by
      rw [hm.1, hp.1, w833363 K F D u hs S q0 q hb w029106 hf d]
      have := w066682 d
      push_cast
      linarith
    have w350021 := w219211 hR hla
    have w459547 : w875373 (S.w d 2 ^ 49 * w492462 D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, w088828 d]
      have : w875373 (w492462 D (S.w d) (S.δ d) u) = 0 := w948087 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := w145227 w047883 w070485 hs (w721472 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact w350021), hI hk]
    · intro hk
      obtain ⟨Y, w597482, w651264, w185478⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max w651264 le_rfl), max_lt w185478 w350021⟩
      rcases max_choice Y (S.w d 2 ^ 49 * w492462 D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact w597482
      · exact w459547
  · intro d
    rw [w847387, w847387]
    exact hE d

theorem w212302 : w875373 (0 : Γ) = 0 := by
  simp [w875373]

theorem w380943 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w596338 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [w875373]
  rcases eq_or_ne b 0 with rfl | w055743
  · simp [w875373]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w055743
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem w830229 {a : Γ} (ha : w875373 a = 0) : w875373 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [w875373]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem w157572 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact w596338 ha (w830229 hb)

theorem w313926 {a : Γ} (ha : w875373 a = 0) (n : ℕ) : w875373 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact w380943
  | succ n ih => rw [pow_succ]; exact w596338 ih ha

theorem w769234 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w939940 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem w845083 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, w875373 (f i) = 0) :
    w875373 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact w212302
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem w649385 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0)
    (v : Fin 4 → F) : w875373 (n746359 w v) = 0 :=
  w845083 _ _ fun i => h0 (v i)

theorem w073425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    w875373 (pp D w v i j) = 0 := by
  unfold pp
  exact w157572 (h0 _) (w313926 (w649385 h0 v) 2)

theorem w242023 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0) (v : Fin 4 → F) : w875373 (f670928 D w v) = 0 := by
  unfold f670928
  exact w845083 _ _ fun c => w073425 D h0 v c.1 c.2

theorem w545554 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0) (v : Fin 4 → F) : w875373 (o153732 D w v) = 0 := by
  unfold o153732
  exact w769234 (w073425 D h0 v 0 1) (w073425 D h0 v 2 3)

theorem w357896 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, w875373 (w g) = 0)
    (v : Fin 4 → F) : w875373 (v081207 w v) = 0 := by
  unfold v081207
  exact w157572 (w939940 (w769234 (h0 _) (h0 _))
    (w769234 (h0 _) (h0 _))) (w649385 h0 v)

theorem w972842 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, w875373 (w g) = 0) (v : Fin 4 → F) :
    w875373 (w648164 D w δ v) = 0 := by
  unfold w648164
  exact w157572 (h0 _) (w313926 (w649385 h0 v) 4)

theorem w329653 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, w875373 (w g) = 0) (v : Fin 4 → F) :
    w875373 (w439130.w559789.w541482 D w δ v) = 0 := by
  unfold w439130.w559789.w541482
  split_ifs
  · exact w596338 (h0 _) (w313926 (w649385 h0 v) 3)
  · exact w972842 D δ h0 v
  · exact w972842 D δ h0 _

theorem w562722 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, w875373 (w g) = 0)
    (v : Fin 4 → F) : w875373 (w439130.w559789.w450672 D w δ v) = 0 := by
  have e := w242023 D h0 v
  have n := w545554 D h0 v
  have s := w357896 h0 v
  have j := w329653 D δ h0 v
  have a := w649385 h0 v
  unfold w439130.w559789.w450672
  refine w769234 (w769234 ?_ ?_) (w769234 ?_ ?_)
  · exact w313926 (w596338 e n) 7
  · exact w313926 (w157572 (w596338
      (w313926 (w157572 (h0 _) a) 7) (w313926 e 2))
      (w313926 s 5)) 7
  · exact w596338 (w313926 (w596338 s e) 6)
      (w313926 j 8)
  · exact w313926 j 14

theorem w012290 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, w875373 (w g) = 0)
    (v : Fin 4 → F) : w875373 (w439130.w559789.w492462 D w δ v) = 0 := by
  unfold w439130.w559789.w492462
  split_ifs
  · exact w562722 D δ h0 _
  · exact w313926 (w769234 (w242023 D h0 v)
      (w845083 _ _ fun k => w972842 D δ h0 _)) 14

theorem w033386 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem w786162 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem w193171 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b)
    (ho : w875373 a = w875373 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem w158265 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.w579066 2 ≠ 0 := (S.w579066).ne_zero_iff.mpr h2
  have hs : S.w579066 2 < 1 := S.small
  have w429480 : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : w553964 (S.w579066 2) < w553964 1 := by
    rcases (w033386 h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (w193171 h0 w429480 h (by rw [S.w342915, w380943])) hs.ne
  apply w786162 w429480
  rw [S.size]
  exact hl

theorem w700817 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : v885041 w v X ≤ v885041 w v X' := by
  have key : ∀ E : F, v885041 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [v885041, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem w791022 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → v885041 S.w579066 (u ∘ σ) E = w492462 D S.w579066 S.δ0 u) ∧
      (σ 0 ∉ I → v885041 S.w579066 (u ∘ σ) E < w492462 D S.w579066 S.δ0 u) := by
  have w693242 := w376705 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, w607907, -, w670323, w315391, -⟩ := hL
  have w564338 : w897359 D (u ∘ σ) := w693242.2.1
  obtain ⟨-, -, d, -, -⟩ := w615454 S u hM
  have hnl := w670323 K F D u hs (S.w d) (S.δ d) (q d) (w158265 S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      w293445 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have w867565 : w733006 D (S.w d) (S.δ d) (q d) u (σ 0) =
      v885041 (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold w733006
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, w745764⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with w656409
  have w401770 : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have w817546 := w315391 K F D (u ∘ σ) w564338 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' w401770 hE
    (by rw [hcomp]; exact w745764)
  have hsy := w607907 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hF0
  rw [hsy.2.1 σ] at w817546
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := hsy.1
  have w234141 : w875373 (w492462 D S.w579066 S.δ0 u) = 0 := w012290 D S.δ0 S.w342915 u
  have w740289 : S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u < w492462 D S.w579066 S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr w221876) (pow_lt_one₀ zero_le S.small (by norm_num))
  have w905030 := lt_of_le_of_lt w817546 w740289
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have w590547 : w733006 D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [w867565, v885041, e1, map_pow]
  have hy0 : v885041 S.w579066 (u ∘ σ) E' = S.w579066 (y ^ 7) := by
    rw [v885041, map_pow]
  have w240261 : w553964 (S.w579066 (y ^ 7)) = w553964 (S.w d (y ^ 7)) := (S.size d _).symm
  have w088828 : w875373 (S.w579066 (y ^ 7)) = 0 := S.w342915 _
  have hmax : v885041 S.w579066 (u ∘ σ) E ≤ max (v885041 S.w579066 (u ∘ σ) E') (v885041 S.w579066 (u ∘ σ) (E - E')) := by
    have h : S.w579066 E ≤ max (S.w579066 E') (S.w579066 (E - E')) := by
      calc S.w579066 E = S.w579066 (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.w579066.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (w700817 _ _ h)
    · exact le_max_of_le_right (w700817 _ _ h)
  constructor
  · intro hk
    have w573381 : S.w d (y ^ 7) = w492462 D S.w579066 S.δ0 u := by
      rw [← w590547]
      exact (hT (σ 0) d).1 hk
    have w713276 : S.w579066 (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [w573381]; exact w221876
      exact (S.w579066).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : v885041 S.w579066 (u ∘ σ) E' = w492462 D S.w579066 S.δ0 u := by
      rw [hy0]
      exact w193171 w713276 w221876 (by rw [w240261, w573381]) (by rw [w088828, w234141])
    have w827890 : S.w579066 (E - E') < S.w579066 E' := by
      by_contra w112245
      have h2 := w700817 S.w579066 (u ∘ σ) (not_lt.mp w112245)
      rw [heq] at h2
      exact absurd w905030 (not_lt.mpr h2)
    have w105981 : S.w579066 E = S.w579066 E' := S.w579066.map_eq_of_sub_lt w827890
    rw [← heq]
    exact le_antisymm (w700817 _ _ w105981.le) (w700817 _ _ w105981.ge)
  · intro hk
    obtain ⟨Y, w597482, w482259, w297935⟩ := (hT (σ 0) d).2 hk
    rw [w590547] at w482259
    have h1 : v885041 S.w579066 (u ∘ σ) E' < w492462 D S.w579066 S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr w221876
      · have w569949 : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ w482259) zero_le)
        have w108215 : w553964 Y < w553964 (w492462 D S.w579066 S.δ0 u) := by
          rcases (w033386 w569949 w297935.le).lt_or_eq with h | h
          · exact h
          · exact absurd (w193171 w569949 w221876 h (by rw [w597482, w234141])) w297935.ne
        apply w786162 w221876
        rw [w240261]
        exact lt_of_le_of_lt (w033386 hz w482259) w108215
    exact lt_of_le_of_lt hmax (max_lt h1 w905030)


theorem w033151 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) :
    ∀ i j, i ≠ j → S.w579066 (u i) < n746359 S.w579066 u → S.w579066 (u j) = n746359 S.w579066 u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra w055743
  have hb : S.w579066 (u b) < n746359 S.w579066 u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ b)) w055743
  have w615437 : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.w579066 (u i) := zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr w615437)
  have small : ∀ x : F, S.w579066 x < n746359 S.w579066 u → S.w579066 (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self w615437, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases w110581 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, w110581]
    exact small _ ha
  by_cases w246939 : j = b
  · apply hc 0
    rw [map_zero, sub_zero, w246939]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji w110581 w246939, Finset.sum_insert (by simp [hji, w110581, w246939]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff w615437, add_mul, div_mul_cancel₀ _ w615437]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.w579066).map_add_lt ha hb

theorem w451635 {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem w727260 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (w451635 hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (w451635 hN hc' ha h)

theorem w431003 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : w897359 D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / n746359 w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : v407895 D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold v407895
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem w458291 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : w897359 D u) (h : w (u 0 + u 1) = n746359 w u) :
    f670928 D w u ≤ o153732 D w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < n746359 w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have w982834 : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = n746359 w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := w727260 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [w431003 D u w hs, w431003 D u w hs, w431003 D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = n746359 w u := by rwa [add_comm]
  have w248954 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have w959590 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have w109661 : pp D w u 1 0 ≤ o153732 D w u := w407444 D w u 0 1 ▸ w248954
  have w983546 : pp D w u 3 2 ≤ o153732 D w u := w407444 D w u 2 3 ▸ w959590
  have w308836 : pp D w u 0 2 ≤ o153732 D w u := (w982834 0 1 2 3 h0 h1 h).trans (max_le w248954 w959590)
  have w061671 : pp D w u 0 3 ≤ o153732 D w u :=
    (w982834 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le w248954 w983546)
  have w967918 : pp D w u 1 2 ≤ o153732 D w u :=
    (w982834 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le w109661 w959590)
  have w210787 : pp D w u 1 3 ≤ o153732 D w u :=
    (w982834 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le w109661 w983546)
  have w904936 : pp D w u 2 0 ≤ o153732 D w u := w407444 D w u 0 2 ▸ w308836
  have w125246 : pp D w u 3 0 ≤ o153732 D w u := w407444 D w u 0 3 ▸ w061671
  have w896956 : pp D w u 2 1 ≤ o153732 D w u := w407444 D w u 1 2 ▸ w967918
  have w097651 : pp D w u 3 1 ≤ o153732 D w u := w407444 D w u 1 3 ▸ w210787
  have pd : ∀ i, pp D w u i i ≤ o153732 D w u := fun i => by
    rw [w431003 D u w hs]
    simp
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, w248954, w308836, w061671, w109661, pd 1, w967918, w210787, w904936, w896956, pd 2, w959590, w125246, w097651, w983546, pd 3]

theorem w599454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : w897359 D u) (hz : o153732 D w u < f670928 D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < n746359 w u → w (u j) = n746359 w u) : ∀ i, w (u i) = n746359 w u := by
  intro i
  by_contra w802658
  have hi : w (u i) < n746359 w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) w802658
  refine hz.not_ge (w458291 D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < n746359 w u → w (u a + u b) = n746359 w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem w675135 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w680264 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : w897359 D u) (hz : o153732 D w u < f670928 D w u)
    (hu : ∀ i, w (u i) = n746359 w u) : w623087 D w u := by
  have hN : 0 < n746359 w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (v407895 D (u i) - v407895 D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [w675135 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < n746359 w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra w112245
  rw [not_lt] at w112245
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * v407895 D (u i) = D (u i) := fun i => by
    unfold v407895
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (v407895 D (u 1) - v407895 D (u 3)) =
      -(u 0 * (v407895 D (u 0) - v407895 D (u 1)) + u 2 * (v407895 D (u 2) - v407895 D (u 3))) := by
    linear_combination hD - v407895 D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (v407895 D (u 0) - v407895 D (u 1))) (w (v407895 D (u 2) - v407895 D (u 3))) :=
    ⟨_, rfl⟩
  have w254759 : w (v407895 D (u 0) - v407895 D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (v407895 D (u 2) - v407895 D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (v407895 D (u 1) - v407895 D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (v407895 D (u 1) - v407895 D (u 3))) ≤ n746359 w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left w254759 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right w112245 zero_le).trans h1) hN
  have h3 : ∀ i, w (v407895 D (u i) - v407895 D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : v407895 D (u 0) - v407895 D (u 3) =
          (v407895 D (u 0) - v407895 D (u 1)) + (v407895 D (u 1) - v407895 D (u 3)) := by ring
      show w (v407895 D (u 0) - v407895 D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le w254759 h13
    · exact h13
    · exact h23
    · show w (v407895 D (u 3) - v407895 D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have w264725 : ∀ i j, w (v407895 D (u i) - v407895 D (u j)) ≤ M := fun i j => by
    have e : v407895 D (u i) - v407895 D (u j) =
        (v407895 D (u i) - v407895 D (u 3)) - (v407895 D (u j) - v407895 D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have w509288 : M ^ 7 ≤ o153732 D w u := by
    unfold o153732
    rw [hpp, hpp, hM]
    rcases le_total (w (v407895 D (u 0) - v407895 D (u 1))) (w (v407895 D (u 2) - v407895 D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (w264725 _ _) 7).trans w509288

theorem w398978 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b) (h : a ≤ b) :
    w875373 b ≤ w875373 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem w997390 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a / b) = w875373 a - w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem w732867 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.w579066 (u i) = n746359 S.w579066 u) (hM : w492574 u S) :
    (Function.support fun d => w875373 (n746359 (S.w d) u)).Finite ∧ ∑ᶠ d, w875373 (n746359 (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, w579870⟩ := w615454 S u hM
  have w615437 : u i ≠ 0 := by
    intro h
    simp [h, w875373] at w579870
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.w579066).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.w579066).ne_zero_iff.mpr w615437)
  have w579066 : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, n746359 (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, w875373 (n746359 (S.w d) u) ≤ w875373 (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ n746359 (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine w398978 (w579066 d k) (w579066 d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | w875373 (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => w875373 (n746359 (S.w d) u)) ⊆
      ⋃ k, {d | w875373 (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : w875373 (n746359 (S.w d0) u) < w875373 (S.w d0 (u j)) := by
    rw [map_div₀, w997390 (w579066 d0 j) (w579066 d0 i)] at w579870
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | w875373 (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => w875373 (n746359 (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => w875373 (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem w099434 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.w579066 (w403562 D (S.δ d) g h - w403562 D S.δ0 g h) ≤ max (S.w579066 (v407895 D g)) (S.w579066 (v407895 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.w579066 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.w579066 (2 * x) ≠ 0 := (S.w579066).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : w403562 D (S.δ d) g h - w403562 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * v407895 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * v407895 D g := by
    unfold w403562 symbol v407895
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem w034367 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ (g * h) k - w403562 D δ g k - w403562 D δ h k) ≤ w (v407895 D k) := by
  have hm := hA.mul g h
  have e : w403562 D δ (g * h) k - w403562 D δ g k - w403562 D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * v407895 D k / (2 * (g * h)) := by
    unfold w403562 symbol v407895
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (v407895 D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem w212269 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w576605 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [w875373]
    rfl
  | succ n ih =>
    rw [pow_succ, w212269 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem w845417 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : w875373 a = w875373 b) (h : a < b) :
    w553964 a < w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem w128401 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem w513572 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine w128401 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact w845417 ((S.w579066).ne_zero_iff.mpr hx) ((S.w579066).ne_zero_iff.mpr hy)
    (by rw [S.w342915, S.w342915]) h

theorem w400068 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {x y : F} (h : S.w579066 (x - y) < S.w579066 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := w513572 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem w141496 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = n746359 w u)
    (w595136 : n746359 w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 w595136)]

theorem w531876 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {u : Fin 4 → F} (w713276 : ∀ i, u i ≠ 0)
    (hN : w623087 D S.w579066 u) (d : S.Dir) : w623087 D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, w513572 S h1 d, w513572 S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < n746359 w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (w713276 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.w579066 u c.1 c.2)
  have hep : f670928 D S.w579066 u = pp D S.w579066 u c.1 c.2 := hc
  have step : ∀ i j, pp D S.w579066 u i j ≤ o153732 D S.w579066 u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.w579066 u i j < pp D S.w579066 u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact w513572 S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem w730814 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hz : o153732 D S.w579066 u < f670928 D S.w579066 u) (hu : ∀ i, S.w579066 (u i) = n746359 S.w579066 u)
    (hN : w623087 D S.w579066 u) : w541482 D S.w579066 S.δ0 u ^ 14 < w492462 D S.w579066 S.δ0 u := by
  obtain ⟨L, hs, hb, w029106, hf, hT, hM, -⟩ := hS
  obtain ⟨-, w047883, w833363, -, -, -⟩ := L
  have w713276 := hs.ne
  have w254759 : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have w595136 : n746359 S.w579066 u ≠ 0 := by
    rw [← hu 0]
    exact (S.w579066).ne_zero_iff.mpr (w713276 0)
  have w739633 : S.w579066 2 < 1 := by simpa using S.small
  have w682118 : ∀ d, S.w d 2 < 1 := fun d => by
    have := w513572 S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨w669257, -, w184270⟩ := w047883 K F D u hs S.w579066 S.δ0 q0 w739633 S.w121116 w029106
  have w181890 := w184270 hz
  have w276914 : w541482 D S.w579066 S.δ0 u ^ 14 ≤ w450672 D S.w579066 S.δ0 u := by
    unfold w450672
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : w492462 D S.w579066 S.δ0 u ≤ w541482 D S.w579066 S.δ0 u ^ 14 := not_lt.mp hlt
  have w555993 : w541482 D S.w579066 S.δ0 u ^ 14 = w492462 D S.w579066 S.δ0 u := le_antisymm (w276914.trans_eq w181890.symm) hle
  have w632629 : w541482 D S.w579066 S.δ0 u ≠ 0 := by
    have w428469 : w541482 D S.w579066 S.δ0 u ^ 14 ≠ 0 := w555993 ▸ w669257
    exact fun h => w428469 (by rw [h]; norm_num)
  have w890153 : v081207 S.w579066 u = 1 := by
    unfold v081207
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self w595136]
  have w802460 : f670928 D S.w579066 u * o153732 D S.w579066 u ≤ w541482 D S.w579066 S.δ0 u ^ 2 := by
    have w922698 : (f670928 D S.w579066 u * o153732 D S.w579066 u) ^ 7 ≤ w450672 D S.w579066 S.δ0 u := by
      unfold w450672
      exact le_max_of_le_left (le_max_left _ _)
    have h : (f670928 D S.w579066 u * o153732 D S.w579066 u) ^ 7 ≤ (w541482 D S.w579066 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact w922698.trans (w181890.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have w550553 : (S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2 ≤ w541482 D S.w579066 S.δ0 u ^ 2 := by
    have hz2 : ((S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2 / v081207 S.w579066 u ^ 5) ^ 7 ≤
        w450672 D S.w579066 S.δ0 u := by
      unfold w450672
      exact le_max_of_le_left (le_max_right _ _)
    rw [w890153, one_pow, div_one] at hz2
    have h : ((S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2) ^ 7 ≤
        (w541482 D S.w579066 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (w181890.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have w076856 : f670928 D S.w579066 u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.w579066 (u 0 + u 1) / n746359 S.w579066 u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr w595136), ← hu 1]
    exact hN.2.1
  have hB0 : S.w579066 (u 0 + u 1) / n746359 S.w579066 u ≠ 0 := div_ne_zero ((S.w579066).ne_zero_iff.mpr w254759) w595136
  have hc1 : (S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u < w541482 D S.w579066 S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ w076856))
    calc ((S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u) ^ 2
        = (S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 *
          ((S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2) := by
          rw [mul_pow, pow_two ((S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7), mul_assoc]
      _ < (S.w579066 (u 0 + u 1) / n746359 S.w579066 u) ^ 7 * f670928 D S.w579066 u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ w541482 D S.w579066 S.δ0 u ^ 2 := w550553
  have w009678 : o153732 D S.w579066 u < w541482 D S.w579066 S.δ0 u := by
    rcases eq_or_ne (o153732 D S.w579066 u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr w632629
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc o153732 D S.w579066 u ^ 2 = o153732 D S.w579066 u * o153732 D S.w579066 u := pow_two _
        _ < f670928 D S.w579066 u * o153732 D S.w579066 u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ w541482 D S.w579066 S.δ0 u ^ 2 := w802460
  have hP : S.w579066 (∏ i, u i) = n746359 S.w579066 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have w605446 : w541482 D S.w579066 S.δ0 u = S.w579066 ((∏ i, u i) * w793085 D S.δ0 u ^ 7) * n746359 S.w579066 u ^ 3 := by
    unfold w541482
    rw [if_pos hN]
  have w513829 : w541482 D S.w579066 S.δ0 u = S.w579066 (u 3 * w793085 D S.δ0 u) ^ 7 := by
    rw [w605446, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have w491158 : ∀ i j, pp D S.w579066 u i j ≤ f670928 D S.w579066 u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2) (Finset.mem_univ (i, j))
  have w857782 : S.w579066 ((u 0 + u 1) / u 1) * S.w579066 (v407895 D (u 1 / u 3)) <
      S.w579066 (u 3 * w793085 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← w513829, mul_pow, map_div₀, hu 1, ← w141496 D S.w579066 u hu w595136 1 3]
    exact (mul_le_mul_right (w491158 1 3) _).trans_lt hc1
  have w759487 : (u 0 + u 1) / u 1 * v407895 D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * v407895 D (u 2 / u 3) := by
    have h1 := w713276 1
    have h2 := w713276 2
    have h3 := w713276 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have w619306 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold v407895
    rw [w619306]
    field_simp
  have w944431 : S.w579066 ((u 0 + u 1) / u 1) * S.w579066 (v407895 D ((u 0 + u 1) / u 3)) <
      S.w579066 (u 3 * w793085 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← w513829, ← map_mul, w759487, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self w595136,
      one_mul, ← w141496 D S.w579066 u hu w595136 2 3]
    exact (le_max_right _ _ : pp D S.w579066 u 2 3 ≤ o153732 D S.w579066 u).trans_lt w009678
  have w694113 : ∀ δ : F → F, u 3 * w793085 D δ u =
      (u 0 + u 1) / u 1 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := w713276 1
    have h3 := w713276 3
    unfold w793085
    field_simp
  rw [w694113] at w857782 w944431
  have w036682 : ∀ d, S.w d (w793085 D (S.δ d) u) = S.w d (w793085 D S.δ0 u) := by
    intro d
    have hd := w400068 S (x := u 3 * w793085 D (S.δ d) u) (y := u 3 * w793085 D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (w713276 3)) hd
    · rw [w694113, w694113, ← mul_sub, map_mul]
      rcases le_max_iff.mp (w099434 S d (div_ne_zero (w713276 1) (w713276 3)) (div_ne_zero w254759 (w713276 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt w857782
      · exact (mul_le_mul_right h _).trans_lt w944431
  have hg : (∏ i, u i) * w793085 D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply w632629
    rw [w605446, h, map_zero, zero_mul]
  have w264725 : ∀ d, 0 ≤ w875373 (S.w d ((∏ i, u i) * w793085 D S.δ0 u ^ 7)) + 3 * w875373 (n746359 (S.w d) u) := by
    intro d
    have w070265 := w531876 S w713276 hN d
    obtain ⟨w659018, -, w384879⟩ := w047883 K F D u hs (S.w d) (S.δ d) (q d) (w682118 d) (S.ap d) (hf d)
    have w528665 := w384879 w070265.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : n746359 (S.w d) u = S.w d (u k) := hk
    have w901503 : w541482 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * w793085 D S.δ0 u ^ 7) * n746359 (S.w d) u ^ 3 := by
      unfold w541482
      rw [if_pos w070265]
      simp only [map_mul, map_pow, w036682 d]
    have hG : (∏ i, u i) * w793085 D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (w713276 k))
    have w868025 : w541482 D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * w793085 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [w901503, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have w596238 : w541482 D S.w579066 S.δ0 u = S.w579066 ((∏ i, u i) * w793085 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [w605446, map_mul S.w579066 _ (u k ^ 3), map_pow, hu k]
    have hlg : w553964 (w541482 D (S.w d) (S.δ d) u ^ 14) = w553964 (w492462 D (S.w d) (S.δ d) u) := by
      rw [w833363 K F D u hs S q0 q hb w029106 hf d, w868025, ← map_pow, S.size, map_pow, ← w596238, w555993]
    have w352975 : w541482 D (S.w d) (S.δ d) u ^ 14 ≤ w492462 D (S.w d) (S.δ d) u := by
      rw [w528665]
      unfold w450672
      exact le_max_of_le_right (le_max_right _ _)
    have w800745 : w541482 D (S.w d) (S.δ d) u ≠ 0 := by
      rw [w868025]
      exact (S.w d).ne_zero_iff.mpr hG
    have w088828 := w398978 (pow_ne_zero 14 w800745) w659018 hlg w352975
    have hfl : w875373 (w492462 D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * w793085 D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : n746359 (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (w713276 k)
    rw [hfl, w576605 w800745, w901503, w212269 hgd (pow_ne_zero 3 hnd),
      w576605 hnd] at w088828
    push_cast at w088828
    omega
  obtain ⟨w546687, w959942⟩ := w732867 S u hu hM
  have h3 : (Function.support fun d => 3 * w875373 (n746359 (S.w d) u)).Finite := by
    refine w546687.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have w446516 : ∑ᶠ d, (w875373 (S.w d ((∏ i, u i) * w793085 D S.δ0 u ^ 7)) + 3 * w875373 (n746359 (S.w d) u)) =
      3 * ∑ᶠ d, w875373 (n746359 (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg w264725
  rw [w446516] at hnn
  omega

theorem w221181 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w832529 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w929119 {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem w109324 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem w519415 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : n746359 w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem w585223 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w573381 : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    v885041 w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (w573381 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := w573381 0
    have := w573381 1
    have := w573381 2
    have := w573381 3
    field_simp
  unfold v885041
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem w473849 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : w623087 D w v) :
    w541482 D w δ v = w ((v 0 + v 1) / v 3 * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have w360284 : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (w573381 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self w360284, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := w573381 0
    have := w573381 1
    have := w573381 2
    have := w573381 3
    field_simp
  unfold w541482 w793085
  rw [if_pos hN, w519415 w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem w968560 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * w403562 D δ (-1) b) ≤ w (D b) := by
  have e : b * w403562 D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold w403562 symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have w258490 : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ w258490]
  exact w109324 w δ hA

theorem w836475 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * v489398 D δ q (U * V) b + b * v407895 D (U * V) * (v407895 D b - v407895 D (U * V))) -
      (b ^ 2 * v489398 D δ q U b + b * v407895 D U * (v407895 D b - v407895 D U)) =
    b ^ 2 * (v489398 D δ q (U * V) b - v489398 D δ q U b - v489398 D δ q V b) + b ^ 2 * v489398 D δ q V b +
      v407895 D V * (b * v407895 D b - 2 * b * v407895 D U - b * v407895 D V) := by
  rw [w221181 D hU hV]
  ring

theorem w336760 {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem w577623 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (w713276 : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (w503105 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q)
    (h2 : (2 : F) ≠ 0)
    (w451795 : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (v489398 D δ q (g * g') h - v489398 D δ q g h -
      v489398 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (w632629 : (w ((u 0 + u 1) / u 3 * w403562 D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (w057948 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (w057948 D δ q u / u 0 + w057948 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, w860044⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, w119769⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, w885043⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, w099048⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have w183632 := w713276 0
  have hne1 := w713276 1
  have hne2 := w713276 2
  have w350953 := w713276 3
  have w055743 : b ≠ 0 := by rw [w860044]; exact div_ne_zero hoff w350953
  have w416294 : U ≠ 0 := by rw [w119769]; exact div_ne_zero (neg_ne_zero.mpr hne1) w350953
  have hV0 : V ≠ 0 := by rw [w885043]; exact div_ne_zero w183632 hne1
  have hx0 : x ≠ 0 := by rw [w099048]; exact div_ne_zero hne1 w350953
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr w350953
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [w860044, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have w127267 : w b ≤ 1 := hwb.le
  have w511238 : w 2 ≤ 1 := w503105.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [w860044]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [w860044]
    field_simp
    linear_combination hsum
  have w281255 : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have w629270 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at w281255
    exact zero_ne_one w281255
  obtain ⟨w637178, w651203⟩ : ∃ X, X = b ^ 2 * v489398 D δ q U b + b * v407895 D U * (v407895 D b - v407895 D U) :=
    ⟨_, rfl⟩
  obtain ⟨w359725, w090455⟩ : ∃ X, X = b ^ 2 * v489398 D δ q (U * V) b +
      b * v407895 D (U * V) * (v407895 D b - v407895 D (U * V)) := ⟨_, rfl⟩
  have w859947 : w057948 D δ q u = w637178 / (1 + b) ^ 2 := by
    rw [w651203, w860044, w119769]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have w694113 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have w603222 : w057948 D δ q (u ∘ swap 0 1) = w359725 / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [w119769, w885043]; field_simp
    rw [w090455, hUV, w860044]
    simp only [w057948, e0, e1, w694113, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (w057948 D δ q u / u 0 + w057948 D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (w637178 - w359725) + b * w359725) / (1 + b) ^ 2 := by
    rw [w859947, w603222]
    field_simp
    rw [hbu]
    ring
  have w244328 : w w359725 ^ 49 ≤ R := by
    have e : u 3 * (w057948 D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * w359725 / (1 + b) ^ 2 := by
      rw [w603222]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, w281255, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, w358442⟩ : ∃ m, m = max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← w358442] at hm
  have hwa : w (v407895 D V) ≤ m := by rw [w358442, w885043]; exact le_max_left _ _
  have w826361 : D b = -(u 2 / u 3) * v407895 D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 w350953
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold v407895
    field_simp
  have w347625 : w (D b) ≤ m := by
    rw [w826361, Valuation.map_mul, Valuation.map_neg, unit, one_mul, w358442]
    exact le_max_right _ _
  have w562422 : b * v407895 D b = D b := by
    unfold v407895
    field_simp
  have hUx : U = -x := by rw [w119769, w099048, neg_div]
  have w036682 : b * v407895 D x = -(u 0 / u 3 * v407895 D (u 0 / u 1) + u 2 / u 3 * v407895 D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [w860044, w099048]
    unfold v407895
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (v407895 D U) ≤ m := by
    rw [hUx, w832529, ← Valuation.map_mul, w036682, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, w358442]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, w358442]
      exact le_max_right _ _
  rw [← w860044, ← w099048] at hJ1
  rw [← w860044] at w632629
  obtain ⟨M, w357003⟩ : ∃ M, M = max (max (w (b * w403562 D δ x b)) (w (b * w403562 D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [w357003]
    exact w929119 (w929119 hJ1 w632629) hm
  have hmM : m ≤ M := by rw [w357003]; exact le_max_right _ _
  have w592326 : w (b * w403562 D δ x b) ≤ M := by
    rw [w357003]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have w492095 : w (b * w403562 D δ (u 0 / u 3) b) ≤ M := by
    rw [w357003]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have w878628 : w (D b) ≤ M := le_trans w347625 hmM
  have w032394 : ∀ g, w (b * g) ≤ w b * w (v407895 D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, w562422]
    exact w878628
  have w328980 : w (b * w403562 D δ U b) ≤ M := by
    have em := w034367 D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 w055743
    have w094317 : b * w403562 D δ U b = b * w403562 D δ (-1) b + b * w403562 D δ x b +
        b * (w403562 D δ (-1 * x) b - w403562 D δ (-1) b - w403562 D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [w094317]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ w592326) ?_
    · exact le_trans (w968560 D w δ hA h2 w055743) w878628
    · refine w032394 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have w772488 : w (b * w403562 D δ V b) ≤ M := by
    have em := w034367 D w δ hA h2 hV0 hx0 w055743
    have hVx : u 0 / u 3 = V * x := by rw [w885043, w099048]; field_simp
    have w951878 : b * w403562 D δ V b = b * w403562 D δ (u 0 / u 3) b - b * w403562 D δ x b -
        b * (w403562 D δ (V * x) b - w403562 D δ V b - w403562 D δ x b) := by
      rw [hVx]
      ring
    rw [w951878]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w w492095 w592326) ?_
    refine w032394 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have w597089 : w b * w (v407895 D b) ≤ M := by rw [← Valuation.map_mul, w562422]; exact w878628
  have w857782 : w (b ^ 2 * (v489398 D δ q (U * V) b - v489398 D δ q U b - v489398 D δ q V b)) ≤ M ^ 2 := by
    have hl := w451795 U b V w416294 w055743 hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine w336760 ?_ ?_ w597089
      · rw [← Valuation.map_mul]; exact w328980
      · exact le_trans hbe hmM
    have w127074 : w b * size D w δ V b ≤ M := by
      unfold size
      refine w336760 ?_ ?_ w597089
      · rw [← Valuation.map_mul]; exact w772488
      · exact le_trans (mul_le_of_le_one_left' w127267) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact w127074
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (v489398 D δ q (U * V) b - v489398 D δ q U b - v489398 D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' w511238)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have w944431 : w (b ^ 2 * v489398 D δ q V b) ≤ M ^ 2 := by
    have w160708 : b ^ 2 * v489398 D δ q V b = (b * w403562 D δ V b) ^ 2 + q V / V ^ 2 * (b * v407895 D b) ^ 2 +
        q b * v407895 D V ^ 2 + b * v407895 D V * (b * v407895 D b) := by
      unfold v489398
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' w127267 2)
    rw [w160708, w562422]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' w772488 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' w878628 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' w127267) (le_trans hwa hmM)) w878628
  have w828013 : w (v407895 D V * (b * v407895 D b - 2 * b * v407895 D U - b * v407895 D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [w562422]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w w878628 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' w511238) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' w127267) (le_trans hwa hmM)
  have hdiff : w (w359725 - w637178) ≤ M ^ 2 := by
    rw [w090455, w651203, w836475 D δ q w416294 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w w857782 w944431) w828013
  have hbound : w (u 3 * (w057948 D δ q u / u 0 + w057948 D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w w359725) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, w281255, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w w359725) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w w359725 ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl w244328
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem w459233 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hz : o153732 D S.w579066 u < f670928 D S.w579066 u) (hu : ∀ i, S.w579066 (u i) = n746359 S.w579066 u)
    (hN : w623087 D S.w579066 u) (w513829 : w541482 D S.w579066 S.δ0 u ^ 14 < w492462 D S.w579066 S.δ0 u)
    (hJ' : w541482 D S.w579066 S.δ0 (u ∘ swap 0 1) ^ 14 < w492462 D S.w579066 S.δ0 u) :
    v885041 S.w579066 u (w057948 D S.δ0 q0 u / u 0 + w057948 D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      w492462 D S.w579066 S.δ0 u := by
  have hs : w897359 D u := hS.2.1
  have hS' := w376705 hS (swap 0 1)
  have hs' : w897359 D (u ∘ swap 0 1) := hS'.2.1
  have hF : w702175 S.w579066 S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hF
  have w451795 := hS.1.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.w579066 S.δ0 q0 S.small S.w121116 hF
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := hsy.1
  have w184270 : w492462 D S.w579066 S.δ0 u = w450672 D S.w579066 S.δ0 u := hsy.2.2 hz
  have w266118 : w492462 D S.w579066 S.δ0 (u ∘ swap 0 1) = w492462 D S.w579066 S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.w579066 (u i) = S.w579066 (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : o153732 D S.w579066 (u ∘ swap 0 1) < f670928 D S.w579066 (u ∘ swap 0 1) := by
    rw [w748902, w847387]
    exact hz
  have hu' : ∀ i, S.w579066 ((u ∘ swap 0 1) i) = n746359 S.w579066 (u ∘ swap 0 1) := fun i => by
    rw [w641135]
    exact hu _
  have hN' : w623087 D S.w579066 (u ∘ swap 0 1) := w680264 D _ S.w579066 hs' hz' hu'
  have w677075 : ∀ i, S.w579066 ((u ∘ swap 0 1) i) = S.w579066 ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have w147078 : (f670928 D S.w579066 u * o153732 D S.w579066 u) ^ 7 ≤ w492462 D S.w579066 S.δ0 u := by
    rw [w184270]
    unfold w450672
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.w579066 (v407895 D (u 0 / u 1))) (S.w579066 (v407895 D (u 2 / u 3))) ^ 2) ^ 49 <
      w492462 D S.w579066 S.δ0 u := by
    have w595136 : n746359 S.w579066 u ≠ 0 := by
      rw [← hu 0]
      exact S.w579066.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.w579066 u i j = S.w579066 (v407895 D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 w595136)]
    have hle : max (S.w579066 (v407895 D (u 0 / u 1))) (S.w579066 (v407895 D (u 2 / u 3))) ^ 7 ≤ o153732 D S.w579066 u := by
      unfold o153732
      rw [hpp, hpp]
      rcases le_total (S.w579066 (v407895 D (u 0 / u 1))) (S.w579066 (v407895 D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : o153732 D S.w579066 u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr w221876
    · have hlt : o153732 D S.w579066 u * o153732 D S.w579066 u < f670928 D S.w579066 u * o153732 D S.w579066 u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : o153732 D S.w579066 u ^ 14 = (o153732 D S.w579066 u * o153732 D S.w579066 u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) w147078
  have hJ1 : (S.w579066 ((u 0 + u 1) / u 3 * w403562 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      w492462 D S.w579066 S.δ0 u := by
    rw [w473849 D S.w579066 S.δ0 u hs.ne hu3 hN] at w513829
    rw [e]
    exact w513829
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have w694113 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have w632629 : (S.w579066 ((u 0 + u 1) / u 3 * w403562 D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      w492462 D S.w579066 S.δ0 u := by
    rw [w473849 D S.w579066 S.δ0 (u ∘ swap 0 1) hs'.ne w677075 hN', e0, e1, w694113,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have w400209 : w293445 D S.w579066 S.δ0 q0 (u ∘ swap 0 1) (w057948 D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ w400209).1
  rw [w585223 S.w579066 _ hs'.ne w677075, w266118, w694113] at hX
  rw [w585223 S.w579066 u hs.ne hu3]
  exact w577623 D S.w579066 S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.w121116 hF h2 (fun g h g' hg hh hg' => (w451795 g h g' hg hh hg').1) hN.2.2 w221876 hm hJ1 w632629 hX

theorem w268150 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (w465394 w926895 : F) (R : Γ)
    (w254759 : w (u 0) = w (u 1)) (h0 : v885041 w u w465394 = R) (hs : v885041 w u (w465394 + w926895) < R) :
    v885041 w (u ∘ swap 0 1) w926895 = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      v885041 w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [v885041, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (w465394 + w926895) < w w465394 := by
    by_contra w112245
    have hle : w w465394 ≤ w (w465394 + w926895) := not_lt.mp w112245
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w w926895 = w w465394 := by
    have h1 : w (w926895 - -w465394) < w (-w465394) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have w754179 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, w754179, hE, w254759]


theorem w419490 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hz : o153732 D S.w579066 u < f670928 D S.w579066 u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : w897359 D u := hS.2.1
  have hu := w599454 D u S.w579066 hs hz (w033151 hS)
  have hN := w680264 D u S.w579066 hs hz hu
  have hS' := w376705 hS (swap 0 1)
  have hz' : o153732 D S.w579066 (u ∘ swap 0 1) < f670928 D S.w579066 (u ∘ swap 0 1) := by
    rw [w748902, w847387]
    exact hz
  have hs' : w897359 D (u ∘ swap 0 1) := hS'.2.1
  have hu' := w599454 D _ S.w579066 hs' hz' (w033151 hS')
  have hN' := w680264 D _ S.w579066 hs' hz' hu'
  have w513829 := w730814 hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have w181890 : w492462 D S.w579066 S.δ0 (u ∘ swap 0 1) = w492462 D S.w579066 S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : w541482 D S.w579066 S.δ0 (u ∘ swap 0 1) ^ 14 < w492462 D S.w579066 S.δ0 u := by
    rw [← w181890]
    exact w730814 hS' hz' hu' hN'
  have hP := w459233 hS hz hu hN w513829 hJ'
  have w076856 : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (w057948 D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : v885041 S.w579066 u (w057948 D S.δ0 q0 u / u 0) = w492462 D S.w579066 S.δ0 u :=
    (w791022 hS 1 _ w076856).1 (by simpa using h0)
  have w400209 : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (w057948 D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := w268150 S.w579066 u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (w791022 hS (swap 0 1) _ w400209).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def w114185 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => w648164 D w δ (u ∘ Equiv.swap 0 k)

theorem w297143 {γ γ' : Γ} (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (hl : w553964 γ = w553964 γ')
    (ho : w875373 γ = w875373 γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem w789752 {γ γ' : Γ} (w918091 : γ' ≠ 0) (hl : w553964 γ < w553964 γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr w918091
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem w323286 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : w875373 γ = w875373 γ') :
    w553964 γ < w553964 γ' := by
  have w918091 : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem w756398 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem w683882 {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem w395276 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, w875373 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := w376705 hS σ
  have hB := (w791022 hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, w029106, hf, hT, -, -⟩ := hS
  have w564338 : w897359 D (u ∘ σ) := hA.2.1
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w350212 := hL.2.1 K F D u hs S.w579066 S.δ0 q0 h2 S.w121116 w029106
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := w350212.1
  have w728137 : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with w059655
  have hBf : S.w579066 f ^ 7 = w492462 D S.w579066 S.δ0 u := by
    rw [← hB]
    unfold v885041
    rw [w728137]
    rfl
  have w260546 : S.w579066 f ≠ 0 := fun h => w221876 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have w701250 : E ≠ 0 := by
    rintro rfl
    exact w260546 (by simp [f])
  have key : ∀ d, S.w d f = S.w579066 f := by
    intro d
    have w573381 := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        w293445 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra w713276
      unfold w733006 at w573381
      rw [dif_neg w713276] at w573381
      exact w221876 w573381.symm
    unfold w733006 at w573381
    rw [dif_pos hex] at w573381
    obtain ⟨hc0, w613851⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with w745764
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = w492462 D S.w579066 S.δ0 u := by
      rw [← w573381]
      unfold v885041
      rw [w728137, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have w817546 := hL.2.2.2.2.1 K F D (u ∘ σ) w564338 S q0 q hb w029106 hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact w613851)
    rw [w350212.2.1 σ, ← hBf] at w817546
    unfold v885041 at w817546
    rw [w728137, Function.comp_apply] at w817546
    have w214820 : S.w d E' = S.w d E := by
      by_cases w004449 : E = E'
      · rw [w004449]
      have w262220 : S.w579066 (E - E') < S.w579066 E := by
        refine w683882 (A := S.w579066 ((∏ i, u i) ^ 2)) (N := S.w579066 (u (σ 0)))
          (t := S.w579066 2) ?_ ?_ ?_ h2 ?_
        · exact (S.w579066.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.w579066.ne_zero_iff).mpr (hu _)
        · exact (S.w579066.ne_zero_iff).mpr w701250
        · simpa only [f, map_div₀, map_mul, map_pow] using w817546
      have hl : w553964 (S.w d (E - E')) < w553964 (S.w d E) := by
        rw [S.size, S.size]
        exact w323286 ((S.w579066.ne_zero_iff).mpr (sub_ne_zero.mpr w004449)) w262220
          (by rw [S.w342915, S.w342915])
      have hlt := w789752 ((S.w d).ne_zero_iff.mpr w701250) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, w214820]
    rw [h1]
    exact w756398 (hv'.trans hBf.symm)
  have w088828 : ∀ d, w875373 (S.w d f) = 0 := fun d => by rw [key d, S.w342915]
  refine ⟨w088828, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have w401770 : algebraMap K F ρ ≠ 0 := fun h => w260546 (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine w297143 ((S.w d).ne_zero_iff.mpr w401770) w260546 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.w342915]
    rw [map_div₀, hd, div_self (by rw [key d]; exact w260546)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr w260546)
  simpa using this

theorem w137558 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : w553964 γ = w553964 γ') :
    w875373 γ' ≤ w875373 γ := by
  have w918091 : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w918091
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem w543949 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, n746359 (S.w d) u = S.w d (u a) ∧ n746359 S.w579066 u = S.w579066 (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := w042134 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := w337596 (S.w579066.ne_zero_iff.mpr hk) h2 (S.w342915 _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (hu a)))] at h3

theorem w696831 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (i j : Fin 4) (h : pp D S.w579066 u i j = f670928 D S.w579066 u) (d : S.Dir) :
    0 ≤ w875373 (pp D (S.w d) u i j) := by
  have hs : w897359 D u := hS.2.1
  have hE : f670928 D (S.w d) u ≤ f670928 D S.w579066 u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.w579066 u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := w543949 S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * v407895 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.w579066 u i j = S.w579066 (u i * u j * v407895 D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.w579066 (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [w875373]
  · have := w137558 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.w342915] at this

theorem w811224 {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem w170647 {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w154220 (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem w097546 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : w381277 D w (u ∘ σ)) :
    w381277 D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := w154220 (pp D w u) (w407444 D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : w694462 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : w694462 j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, w847387, o153732, w210832, w210832, hj] at hi
  rw [e2, o153732, w210832, w210832]
  exact hi

theorem w077983 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) (h3 : w (v 3) = n746359 w v)
    (hk : w (v 1 ^ 2 * v674267 D δ q v + v 0 ^ 2 * v674267 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * v407895 D (v 2 / v 3) * w868153 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * v407895 D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (v674267 D δ q v / v 0 + v 0 * v674267 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      v407895 D (v 2 / v 3) * w868153 D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (f670928 D w v) (w114185 D w δ v) ^ 14 := by
  have hN : n746359 w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (w573381 0)
  have ha : w (v 2) ≤ n746359 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = n746359 w v * n746359 w v * w (v 2) * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (f670928 D w v) (w114185 D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, w648164 D w δ (v ∘ swap 0 k) ≤ max (f670928 D w v) (w114185 D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => w648164 D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (v407895 D (v i / v 3)) ^ 7 / n746359 w v ≤ max (f670928 D w v) (w114185 D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (v407895 D (v i / v 3)) ^ 7 / n746359 w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (n746359 w v), div_eq_mul_inv _ (n746359 w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have w610183 : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (w403562 D δ (g / v 3) (v 2 / v 3)) ^ 7 / n746359 w v ≤
        max (f670928 D w v) (w114185 D w δ v) := by
    intro k g e1 e2 w694113
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [w648164, w641135, hp, e1, e2, w694113, map_mul, map_pow, hP]
    field_simp
  have w012489 := hom 0 (h0 ▸ ha)
  have w802905 := hom 1 (h1 ▸ ha)
  have w538570 := hom 2 le_rfl
  have w630743 := w610183 0 (v 1) rfl rfl rfl
  have w271445 := w610183 1 (v 0) rfl rfl rfl
  have hM := w170647 (w170647 (w170647 w630743 (w170647 w802905 w538570))
    (w170647 w271445 (w170647 w012489 w538570))) w538570
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : v674267 D δ q v / v 0 + v 0 * v674267 D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      v407895 D (v 2 / v 3) * w868153 D v / v 1 =
      (v 1 ^ 2 * v674267 D δ q v + v 0 ^ 2 * v674267 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * v407895 D (v 2 / v 3) * w868153 D v) / (v 0 * v 1 ^ 2) := by
    have := w573381 0
    have := w573381 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact w811224 hN hk hM

theorem w810703 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hz : ¬ w381277 D S.w579066 u) (σ : Perm (Fin 4))
    (h0 : S.w579066 (u (σ 0)) = n746359 S.w579066 u) (h1 : S.w579066 (u (σ 1)) = n746359 S.w579066 u)
    (h3 : S.w579066 (u (σ 3)) = n746359 S.w579066 u) :
    S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have hs : w897359 D u := hS.2.1
  have hs' : w897359 D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.w727026
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (w641135 S.w579066 u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have w036682 : v870906 := hS.1.1.2.2.1
  have hk := (w036682 K F D (u ∘ σ) hs' S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1 (h3.trans hN)).2
  have hb := w077983 D S.w579066 S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : w492462 D S.w579066 S.δ0 u =
      max (f670928 D S.w579066 (u ∘ σ)) (w114185 D S.w579066 S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, w492462, dite_eq_right fun h => hz (w097546 D S.w579066 u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def w357267 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : v895175 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ w381277 D S.w579066 u ∧
  (∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → v885041 S.w579066 (u ∘ σ) E = w492462 D S.w579066 S.δ0 u) ∧
      (σ 0 ∉ I → v885041 S.w579066 (u ∘ σ) E < w492462 D S.w579066 S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, w875373 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.w579066 u i j = f670928 D S.w579066 u → ∀ d, 0 ≤ w875373 (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.w579066 (u (σ 0)) = n746359 S.w579066 u → S.w579066 (u (σ 1)) = n746359 S.w579066 u →
    S.w579066 (u (σ 3)) = n746359 S.w579066 u →
    S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u) ∧
  w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : v895175 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  w841413 : ∀ k, w293445 D S.w579066 S.δ0 q0 (u ∘ σ k) (E k)
  w220534 : ∀ k ∈ I, S.w579066 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.w579066 ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def w479638 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  f670928 D w u ^ 4 * n746359 w u ^ 16
theorem w936297 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hM : w357267 u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1).1
  choose σ E hfix w247376 using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.w579066 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.w579066 ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (w247376 k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, w247376, hc⟩⟩

def w401350 {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem w557010 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : w401350 W c T x) (hy : w401350 W c T y) :
    w401350 W c T (x + y) := by
  unfold w401350 at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem w147799 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : w401350 W c T x) : w401350 W c T (-x) := by
  unfold w401350 at *
  rwa [Valuation.map_neg]

theorem w782841 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : w401350 W c T x) (hy : w401350 W c T y) :
    w401350 W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact w557010 hx (w147799 hy)

theorem w625535 {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : w401350 W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem w509434 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem w938115 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact w509434 hx (by rwa [Valuation.map_neg])

theorem w466223 {F : Type} [Field F] (W : Valuation F Γ) {P Z w273140 ul : F} {N t e : Γ}
    (hN : N ≠ 0) (w483340 : W w273140 = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / w273140) ^ 7 ≤ t ^ 49 * e ^ 14) :
    w401350 W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have w586233 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [w586233]
    rwa [map_div₀, map_mul, map_pow, map_pow, w483340] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold w401350
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem w530408 {F : Type} [Field F] (W : Valuation F Γ) {P Z w273140 ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (w483340 : W w273140 = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / w273140) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, w483340] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem w944544 {t e N w353565 a b w026888 ub : Γ} (ha : w026888 * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : w353565 ≤ N ^ 3 * w026888) (hPb : w353565 ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * w353565 ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * w353565 ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (w353565 * w353565)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * w026888 * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((w026888 * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem w502615 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w840711 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = n746359 W u) :
    ∃ A : Fin 4 → F, (∀ i j, v407895 D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ f670928 D W u * n746359 W u := by
  refine ⟨fun i => v407895 D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [w502615 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ f670928 D W u at h
    have hN : n746359 W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [w439130.w559789.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (v407895 D (u i / u a)) ^ 7) * n746359 W u ≤
        (f670928 D W u * n746359 W u) * n746359 W u := by
      calc _ = W (u i) * n746359 W u * W (v407895 D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ f670928 D W u * n746359 W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem w124834 {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ n746359 W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ n746359 W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ n746359 W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem w545007 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : w357267 u S q0 I) : w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
  rw [w439130.w559789.w492462, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem w919797 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ w381277 D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ w623087 D w (w694462 i (u ∘ σ)) := by
  intro hN
  apply hz
  apply w097546 D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : w694462 0 (u ∘ ⇑(σ * swap 1 i.succ)) = w694462 i (u ∘ σ) := by
    funext j
    simp [w694462]
  rw [e, w847387]
  have h := hN.1
  rwa [show w694462 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, w847387] at h

theorem w169964 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hz : ¬ w381277 D S.w579066 u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.w579066 (u k) = n746359 S.w579066 u) :
    S.w579066 ((∏ i, u i) ^ 2 * (C.E k - v674267 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have hs : w897359 D u := hS.2.1
  have w401429 : w897359 D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.w727026
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) w401429 S.w579066 S.δ0 q0 S.small S.w121116
    hS.2.2.2.1).2 (C.E k) (C.w841413 k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have w573381 : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : w293445 D S.w579066 S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (v674267 D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [w573381]
    refine Or.inr ⟨w919797 hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [w641135]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold w439130.w559789.v885041 at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem w833847 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : w357267 u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.w579066 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ f670928 D S.w579066 u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.w841413 k)
  have h' : v885041 S.w579066 (u ∘ C.σ k) (C.E k) ≤ w492462 D S.w579066 S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [w545007 hM] at h'
  unfold w439130.w559789.v885041 at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem w235057 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hM : w357267 u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, v407895 D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (w601501 : S.w579066 (u k) = n746359 S.w579066 u) (w283160 : S.w579066 (u l) = n746359 S.w579066 u)
    (w723868 : S.w579066 (u j) = n746359 S.w579066 u) :
    w401350 S.w579066 (S.w579066 (∏ i, u i) ^ 2)
      (S.w579066 2 ^ 7 * (f670928 D S.w579066 u ^ 2 * n746359 S.w579066 u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : w897359 D u := hS.2.1
  have hN : n746359 S.w579066 u ≠ 0 := w601501 ▸ S.w579066.ne_zero_iff.mpr (hs.ne k)
  have hR := w545007 hM
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact w601501) (by rw [h1]; exact w283160)
    (by rw [h3]; exact w723868)
  have d1 := w169964 hS hM.1 C σ k h0 w601501
  have d2 := w169964 hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) w283160
  have hc : v674267 D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : w868153 D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [w868153, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (v674267 D S.δ0 q0 (u ∘ σ) / u k + u k * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        v407895 D (u m / u j) * w868153 D (u ∘ σ) / u l) +
      u l * (C.E k - v674267 D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact w557010 (w557010
    (w466223 S.w579066 hN w601501 (hle l) hY) (w466223 S.w579066 hN w601501 (hle l) d1))
    (w466223 S.w579066 hN w283160 (hle k) d2)

theorem w168480 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < f670928 D W u ^ 2 * n746359 W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < w479638 D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : w479638 D W u = (f670928 D W u ^ 2 * n746359 W u ^ 8) ^ 2 := by
    rw [w479638, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem w189238 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hM : w357267 u S q0 I) (C : Choice u S q0 I) :
    S.w579066 (w868153 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
      u k * C.E k) ^ 14 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u := by
  have hs : w897359 D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w579066 (u k))
  have ha' : S.w579066 (u a) = n746359 S.w579066 u := ha.symm
  obtain ⟨A, hA, w914168⟩ := w840711 D S.w579066 u hs.ne a ha'
  have hN : n746359 S.w579066 u ≠ 0 := ha' ▸ S.w579066.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have he : f670928 D S.w579066 u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.w727026
    have hom : v407895 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.w579066 u i j ≠ 0 := by
      rw [w439130.w559789.pp]
      exact div_ne_zero (S.w579066.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.w579066 u i j ≤ f670928 D S.w579066 u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : f670928 D S.w579066 u ^ 2 * n746359 S.w579066 u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.w579066 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, w401350 S.w579066 (S.w579066 (∏ i, u i) ^ 2)
      (S.w579066 2 ^ 7 * (f670928 D S.w579066 u ^ 2 * n746359 S.w579066 u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold w401350
    rw [map_mul, map_mul]
    exact w944544 (w914168 i) (w914168 j) (w124834 _ _ i) (w124834 _ _ j)
  have w152636 : w868153 D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [w868153, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply w168480
  rw [w152636]
  by_cases h4 : ∀ i, S.w579066 (u i) = n746359 S.w579066 u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := w235057 hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := w235057 hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have w042049 := w235057 hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have w182631 := w235057 hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have w682313 := w235057 hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have w734003 := w235057 hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine w625535 ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply w557010
      | apply w782841
      | apply w147799))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.w579066 (u m) < n746359 S.w579066 u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with w782590
    have w600184 : ρ 3 = m := swap_apply_left 3 m
    have w641148 : ∀ i, i ≠ 3 → S.w579066 (u (ρ i)) = n746359 S.w579066 u := fun i hi =>
      w033151 hS m (ρ i) (fun h => hi (ρ.injective (h ▸ w600184).symm)) hm'
    have w277002 := w641148 0 (by decide)
    have w747348 := w641148 1 (by decide)
    have w583709 := w641148 2 (by decide)
    have w078760 : S.w579066 (u (ρ 3)) < n746359 S.w579066 u := w600184 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [w277002, w747348, w583709, ite_true, w078760.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := w235057 hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      w277002 w747348 w583709
    have p2 := w235057 hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      w277002 w583709 w747348
    have w042049 := w235057 hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      w747348 w583709 w277002
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine w938115 (w625535 ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply w557010
        | apply w782841
        | apply w147799))
    · exact w509434 (w509434
        (w530408 S.w579066 hN he w277002 w078760 (w833847 hM C _))
        (w530408 S.w579066 hN he w747348 w078760 (w833847 hM C _)))
        (w530408 S.w579066 hN he w583709 w078760 (w833847 hM C _))

theorem w796430 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem w701766 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem w758322 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero =>
    simp [w553964]
    rfl
  | succ n ih =>
    rw [pow_succ, w796430 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w981783 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero =>
    simp [w875373]
    rfl
  | succ n ih =>
    rw [pow_succ, w701766 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w944040 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  have h := w796430 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem w513911 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem w536753 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : w875373 a = w875373 b) (h : a < b) :
    w553964 a < w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem w674278 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (w513911 hb h') (not_le.mpr h)

theorem w616270 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {x y : F} (h : S.w579066 (x - y) < S.w579066 x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := w536753 ((S.w579066).ne_zero_iff.mpr hxy) ((S.w579066).ne_zero_iff.mpr hx)
    (by rw [S.w342915, S.w342915]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (w513911 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem w336982 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem w932973 (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem w639681 (k l m : Fin 4) (w794563 : k ≠ l) (w815056 : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := w932973 k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem w615441 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, o153732 D w (u ∘ τ) = o153732 D w (w694462 i u) := by
  have t0 : w694462 0 u = u := by
    funext x
    simp [w694462]
  have t1 : ∀ j, w694462 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, w694462 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, o153732 D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := w336982 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have w855738 : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact w407444 D w v _ _
  have n1 : o153732 D w (w694462 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show w694462 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, w210832, w210832, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have w570428 : o153732 D w (w694462 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show w694462 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, w210832, w210832, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : o153732 D w (w694462 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have w408590 : o153732 D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, w210832, w210832]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [w408590, n0, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [w408590, n0, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [w408590, n1, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [w408590, n1, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [w408590, w570428, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [w408590, w570428, w855738 u _ _ _ _ h1, w855738 u _ _ _ _ h2, max_comm]⟩

theorem w861093 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ w381277 D w u)
    (τ : Perm (Fin 4)) : ¬ w623087 D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := w615441 D w u τ
  rw [hi, w847387] at h
  exact hz ⟨i, h⟩

theorem w804345 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ w381277 D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ w623087 D w (w694462 i (u ∘ τ)) :=
  w861093 D w u hz (τ * swap 1 i.succ)

theorem w757435 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.w579066 (x * y * o ^ 7) ≤ S.w579066 e * S.w579066 N ^ 2)
    (hg : S.w579066 g ^ 28 * S.w579066 P ^ 4 < S.w579066 e ^ 4 * S.w579066 N ^ 16) (w830813 : S.w579066 z = S.w579066 N) :
    S.w579066 (P ^ 2 * (o * g / z) ^ 7 / t) < S.w579066 (e ^ 2) := by
  have hpos : 0 < S.w579066 (e ^ 2) := zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have w355409 : S.w579066 x ≠ 0 := (S.w579066).ne_zero_iff.mpr hx
  have w961203 : S.w579066 y ≠ 0 := (S.w579066).ne_zero_iff.mpr hy
  have wz : S.w579066 z ≠ 0 := (S.w579066).ne_zero_iff.mpr hz
  have wt : S.w579066 t ≠ 0 := (S.w579066).ne_zero_iff.mpr ht
  have w574703 : S.w579066 e ≠ 0 := (S.w579066).ne_zero_iff.mpr he
  have w502155 : S.w579066 N ≠ 0 := (S.w579066).ne_zero_iff.mpr hN
  have wo : S.w579066 o ≠ 0 := (S.w579066).ne_zero_iff.mpr ho
  have w814908 : S.w579066 g ≠ 0 := (S.w579066).ne_zero_iff.mpr hg0
  have w745381 : S.w579066 P ≠ 0 := (S.w579066).ne_zero_iff.mpr hP0
  have h1 := w513911 (by simp [w355409, w961203, wo]) hom
  have h2 := w536753 (by simp [w814908, w745381]) (by simp [w574703, w502155])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.w342915, S.w342915]) hg
  have h3 : w553964 (S.w579066 P) = w553964 (S.w579066 x) + w553964 (S.w579066 y) + w553964 (S.w579066 z) + w553964 (S.w579066 t) := by
    rw [hP, map_mul, map_mul, map_mul, w796430 (by simp [w355409, w961203, wz]) wt,
      w796430 (by simp [w355409, w961203]) wz, w796430 w355409 w961203]
  apply w674278 (by simp [w574703])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [w830813] at h3 ⊢
  simp (disch := simp [*]) only [w796430, w758322, w944040]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem w181342 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {u : Fin 4 → F} (hs : w897359 D u) :
    ∃ e : F, e ≠ 0 ∧ f670928 D S.w579066 u = S.w579066 e ∧ ∃ a, n746359 S.w579066 u = S.w579066 (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w579066 (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
  have hna : n746359 S.w579066 u = S.w579066 (u a) := ha
  have hep : f670928 D S.w579066 u = S.w579066 (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : f670928 D S.w579066 u = pp D S.w579066 u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.w727026
  have hle : pp D S.w579066 u i j ≤ f670928 D S.w579066 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.w579066).zero_iff] at h
    simp [v407895, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.w579066).zero_iff] at h
    exact hs.ne a h

theorem w272832 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * v407895 D (u a / u b) ^ 7) ≤ f670928 D w u * n746359 w u ^ 2 := by
  have hle : pp D w u a b ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < n746359 w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem w660350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w776774 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    w868153 D (u ∘ σ) = w868153 D u + 2 * v407895 D (u (σ 0) / u 0) + 2 * v407895 D (u (σ 2) / u 2) := by
  have hsum : ∑ i, v407895 D (u (σ i)) = ∑ i, v407895 D (u i) := Equiv.sum_comp σ (fun i => v407895 D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [w868153, Function.comp_apply]
  rw [w660350 D (hu _) (hu _), w660350 D (hu _) (hu _),
    w660350 D (hu _) (hu _), w660350 D (hu _) (hu _),
    w660350 D (hu _) (hu _), w660350 D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem w516817 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.w579066 (a * b * o ^ 7) ≤ S.w579066 e * S.w579066 N ^ 2) (w133564 : S.w579066 c ≤ S.w579066 N)
    (w490760 : S.w579066 d ≤ S.w579066 N) (h2 : S.w579066 2 < 1) :
    S.w579066 (2 * o) ^ 28 * S.w579066 P ^ 4 < S.w579066 (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.w579066 (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have w739633 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have w354588 : S.w579066 a ≠ 0 := (S.w579066).ne_zero_iff.mpr ha
  have w821038 : S.w579066 b ≠ 0 := (S.w579066).ne_zero_iff.mpr hb
  have w127315 : S.w579066 c ≠ 0 := (S.w579066).ne_zero_iff.mpr hc
  have wd : S.w579066 d ≠ 0 := (S.w579066).ne_zero_iff.mpr hd
  have w574703 : S.w579066 e ≠ 0 := (S.w579066).ne_zero_iff.mpr he
  have w502155 : S.w579066 N ≠ 0 := (S.w579066).ne_zero_iff.mpr hN
  have wo : S.w579066 o ≠ 0 := (S.w579066).ne_zero_iff.mpr ho'
  have w187560 : S.w579066 2 ≠ 0 := (S.w579066).ne_zero_iff.mpr w739633
  have w745381 : S.w579066 P ≠ 0 := (S.w579066).ne_zero_iff.mpr hP0
  have h1 := w513911 (by simp [w354588, w821038, wo]) hom
  have hc1 := w513911 w127315 w133564
  have w110546 := w513911 wd w490760
  have h21 : w553964 (S.w579066 2) < 0 := by
    have := w536753 w187560 one_ne_zero (by rw [S.w342915, ← map_one S.w579066, S.w342915]) h2
    have l1 : w553964 (1 : Γ) = 0 := by
      simp [w553964]
      rfl
    rwa [l1] at this
  have h3 : w553964 (S.w579066 P) = w553964 (S.w579066 a) + w553964 (S.w579066 b) + w553964 (S.w579066 c) + w553964 (S.w579066 d) := by
    rw [hP, map_mul, map_mul, map_mul, w796430 (by simp [w354588, w821038, w127315]) wd,
      w796430 (by simp [w354588, w821038]) w127315, w796430 w354588 w821038]
  apply w674278 (by simp [w574703, w502155])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [w796430, w758322] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem w591041 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem w741425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ w381277 D w u) :
    f670928 D w u ^ 14 ≤ w492462 D w δ u := by
  unfold w492462
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem w407140 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hg : S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u ∨ w868153 D u = 0)
    (σ : Perm (Fin 4)) : S.w579066 (w868153 D (u ∘ σ)) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  have w002244 : w479638 D S.w579066 u = S.w579066 (e ^ 4 * u a ^ 16) := by
    rw [w479638, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.w579066 (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.w579066 (u k) ≤ S.w579066 (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.w579066 (2 * v407895 D (u b / u c)) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u := by
    intro b c
    rw [w002244]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : v407895 D (1 : F) = 0 := by simp [v407895]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, w171211, -⟩ := w932973 b c b
    obtain ⟨τ, h0, h1, -⟩ := w639681 b c m hbc (Ne.symm hmb) (Ne.symm w171211)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := w272832 D S.w579066 u hu b c
    rw [hep, hna] at hom
    exact w516817 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [w776774 D u hu σ]
  refine w591041 S.w579066 (w591041 S.w579066 ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, w002244]
    exact hpos

theorem w211558 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (w387345 : ∀ σ : Perm (Fin 4),
      S.w579066 (w868153 D (u ∘ σ)) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    {k l : Fin 4} (hk : k ∈ I) (w844260 : S.w579066 (u k) = n746359 S.w579066 u) (w160814 : S.w579066 (u l) = n746359 S.w579066 u)
    (w794563 : k ≠ l) : l ∈ I ∧ ∀ d, w875373 (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  have le : ∀ j, S.w579066 (u j) ≤ n746359 S.w579066 u := fun j =>
    Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ j)
  obtain ⟨m, w062960, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.w579066 (u m) = n746359 S.w579066 u := by
    obtain ⟨a, hak, w789970, -⟩ := w932973 k l k
    obtain ⟨b, w051119, hbl, hba⟩ := w932973 k l a
    by_cases ha : S.w579066 (u a) = n746359 S.w579066 u
    · exact ⟨a, hak, w789970, ha⟩
    · exact ⟨b, w051119, hbl, w033151 hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := w639681 k l m w794563 (Ne.symm w062960) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have w961045 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have w918091 : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with w799076
  have w365465 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set w821864 := v674267 D S.δ0 q0 (u ∘ σ) / u k with w612022
  set w559729 := v674267 D S.δ0 q0 (u ∘ ⇑σ') / u l with w948087
  have w848395 : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) w821864 := Or.inr ⟨w804345 D S.w579066 u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, w641135, w844260], by rw [w612022, Function.comp_apply, h0]⟩⟩
  have w454632 : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑σ') w559729 :=
    Or.inr ⟨w804345 D S.w579066 u hz _,
      Or.inl ⟨by rw [Function.comp_apply, w918091, w641135, w160814],
        by rw [w948087, Function.comp_apply, w918091]⟩⟩
  set c := S.w579066 (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.w579066 (P ^ 2 * x ^ 7 / u k) = S.w579066 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have w446966 : (S.w579066 w821864 ^ 7 * c) ^ 7 = w492462 D S.w579066 S.δ0 u := by
    have := (hB σ w821864 w848395).1 (by rw [h0]; exact hk)
    rw [v885041, w365465, Function.comp_apply, h0, hΦ] at this
    exact this
  have w181890 := w741425 D S.w579066 S.δ0 u hz
  have w835017 : w492462 D S.w579066 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.w579066).zero_iff] at w181890
    exact he (pow_eq_zero_iff (by norm_num) |>.mp w181890)
  have w132294 := hK σ (by rw [h0, w844260]) (by rw [h1, w160814]) (by rw [h3, hmN])
  rw [h0, h1, h3] at w132294
  set Y := v407895 D (u (σ 2) / u m) * w868153 D (u ∘ σ) / u l with hY
  set X := v674267 D S.δ0 q0 (u ∘ σ) / u k + u k * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have w755456 : (S.w579066 X ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt w132294 ?_
    have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr w835017)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have w099323 : (S.w579066 Y ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← w365465 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := w272832 D S.w579066 u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := w387345 σ
    rw [w479638, hep, hna] at hg
    have hb := w757435 S (o := v407895 D (u (σ 2) / u m)) (g := w868153 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [w160814, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact w181890
  have w512847 : w821864 + u k / u l * w559729 = X + Y := by
    rw [hX, w612022, w948087, w961045]
    field_simp
    ring
  have hmono : ∀ x y : F, S.w579066 x ≤ S.w579066 y → (S.w579066 x ^ 7 * c) ^ 7 ≤ (S.w579066 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have w051239 : (S.w579066 (w821864 + u k / u l * w559729) ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [w512847]
    rcases le_max_iff.mp ((S.w579066).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) w755456
    · exact lt_of_le_of_lt (hmono _ _ h) w099323
  have hlt : S.w579066 (w821864 + u k / u l * w559729) < S.w579066 w821864 := by
    by_contra w112245
    rw [not_lt] at w112245
    exact absurd (lt_of_le_of_lt (hmono _ _ w112245) w051239) (by rw [w446966]; exact lt_irrefl _)
  have w041078 : w821864 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at w446966
    exact w835017 w446966.symm
  have hr1 : S.w579066 (u k / u l) = 1 := by
    rw [map_div₀, w844260, w160814, div_self]
    rw [← w844260]
    exact (S.w579066).ne_zero_iff.mpr (hu k)
  have w789555 : S.w579066 (u k / u l * w559729) = S.w579066 w821864 := by
    have e1 : u k / u l * w559729 = (w821864 + u k / u l * w559729) - w821864 := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have w993763 : S.w579066 w559729 = S.w579066 w821864 := by
    rw [← w789555, map_mul, hr1, one_mul]
  have w446975 : l ∈ I := by
    by_contra hl
    have := (hB _ w559729 w454632).2 (by rw [w918091]; exact hl)
    rw [v885041, w365465, Function.comp_apply, w918091] at this
    have e2 : S.w579066 (P ^ 2 * w559729 ^ 7 / u l) = S.w579066 w559729 ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, w160814, w844260]
    rw [e2, w993763, w446966] at this
    exact lt_irrefl _ this
  refine ⟨w446975, fun d => ?_⟩
  have w817910 := ((hR σ w821864 w848395 (by rw [h0]; exact hk)).1 d)
  have w414643 := ((hR _ w559729 w454632 (by rw [w918091]; exact w446975)).1 d)
  rw [h0] at w817910
  rw [w918091] at w414643
  have w592256 : S.w d w821864 = S.w d (-(u k / u l * w559729)) := by
    refine w616270 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have w723263 : w559729 ≠ 0 := by
    intro h
    rw [h, map_zero] at w993763
    exact w041078 ((S.w579066).zero_iff.mp w993763.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have w694113 : S.w d (P ^ 2 * w821864 ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * w559729 ^ 7 / u l) := by
    have w033666 : S.w d (P ^ 2 * w821864 ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * w559729)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) w821864, w592256, ← map_pow, ← map_mul, ← map_div₀]
    have w574061 : P ^ 2 * (-(u k / u l * w559729)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * w559729 ^ 7 / u l)) := by
      field_simp
    rw [w033666, w574061, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * w559729 ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ w723263))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [w694113, w701766 (pow_ne_zero _ hrd) hQ, w981783 hrd, w414643] at w817910
  push_cast at w817910
  linarith

theorem w490622 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (C : Choice u S q0 I)
    (w387345 : ∀ σ : Perm (Fin 4),
      S.w579066 (w868153 D (u ∘ σ)) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.w579066 (u m) < n746359 S.w579066 u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := w181342 S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) (C.E m) := C.w841413 m
  have w247376 := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with w799076
  have w365465 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have w181890 := w741425 D S.w579066 S.δ0 u hz
  have w835017 : w492462 D S.w579066 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.w579066).zero_iff] at w181890
    exact he (pow_eq_zero_iff (by norm_num) |>.mp w181890)
  rcases hE with ⟨w752278, -⟩ | ⟨-, ⟨w619423, -⟩ | ⟨-, h2, h3, w214820⟩⟩
  · exact w861093 D S.w579066 u hz σ w752278
  · rw [Function.comp_apply, h0, w641135] at w619423
    exact absurd w619423 (ne_of_lt hmN)
  simp only [Function.comp_apply, w641135, h0] at h2 h3 w214820
  have w008367 : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.w579066 (u (σ 1)) = n746359 S.w579066 u := w033151 hS m (σ 1) (Ne.symm w008367) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have w961045 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have w918091 : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := v674267 D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with w745764
  have is' : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨w804345 D S.w579066 u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, w918091, w641135, h2], by rw [w745764, Function.comp_apply, w918091]⟩⟩
  have w483761 : v885041 S.w579066 (u ∘ ⇑σ') E' ≤ w492462 D S.w579066 S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [v885041, w365465, Function.comp_apply, w918091] at w483761
  rw [v885041, w365465, Function.comp_apply, h0] at w247376
  set c := S.w579066 (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.w579066 (P ^ 2 * x ^ 7 / u m) = S.w579066 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.w579066 x ≤ S.w579066 y → (S.w579066 x ^ 7 * c) ^ 7 ≤ (S.w579066 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with w857782
  set w074002 := v407895 D (u (σ 1) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 2) with w944431
  have w460386 : C.E m = T1 + w074002 := by
    have w053359 : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [w214820, w857782, w944431, w745764, w053359]
    field_simp
  have hr : S.w579066 (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have w653481 : (S.w579066 T1 ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [w857782]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl w483761) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr w835017) (pow_lt_one₀ zero_le hr (by norm_num))
  have w815385 : (S.w579066 w074002 ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← w365465 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := w272832 D S.w579066 u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := w387345 σ
    rw [w479638, hep, hna] at hg
    have hb := w757435 S (o := v407895 D (u (σ 1) / u (σ 3))) (g := w868153 D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact w181890
  have w148147 : (S.w579066 (C.E m) ^ 7 * c) ^ 7 < w492462 D S.w579066 S.δ0 u := by
    rw [w460386]
    rcases le_max_iff.mp ((S.w579066).map_add T1 w074002) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) w653481
    · exact lt_of_le_of_lt (hmono _ _ h) w815385
  rw [hΦ] at w247376
  rw [w247376] at w148147
  exact lt_irrefl _ w148147

theorem w009270 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hI : I.Nonempty) (hM : w357267 u S q0 I) (C : Choice u S q0 I)
    (hg : S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u ∨ w868153 D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have w387345 := w407140 hS hg
  have le : ∀ j, S.w579066 (u j) ≤ n746359 S.w579066 u := fun j =>
    Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.w579066 (u k) = n746359 S.w579066 u
  · obtain ⟨w450000, w532320, w997270⟩ := hA
    have allI : ∀ l, S.w579066 (u l) = n746359 S.w579066 u → l ∈ I := fun l hl => by
      by_cases h : w450000 = l
      · exact h ▸ w532320
      · exact (w211558 hS hM w387345 w532320 w997270 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.w579066 (u i) := zero_lt_iff.mpr ((S.w579066).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.w579066 (u j) = n746359 S.w579066 u
    · have hr := (w211558 hS hM w387345 (allI j hj) hj hi hji).2
      have h1 : S.w579066 (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have w713276 : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, w553964 (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [w553964]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        w337596 ((S.w d).ne_zero_iff.mpr w713276) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact w490622 hS hM C w387345 hm (lt_of_le_of_ne (le m) (hA m hm))

theorem w346675 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem w537383 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : w553964 b ≤ w553964 a) : w875373 b ≤ w875373 a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem w713516 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem w613133 {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem w515793 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.w579066 (u i) = n746359 S.w579066 u) (d : S.Dir) : w875373 (n746359 (S.w d) u) ≤ w875373 (S.w d (u i)) := by
  refine w537383 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : n746359 (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact w346675 (S.w579066.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ k))

theorem w310059 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * w875373 (n746359 (S.w d) u) < w875373 (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.w579066 (u i) := zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (hu i))
  have hji : S.w579066 (u j) ≤ n746359 S.w579066 u :=
    Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ j)
  have hle : S.w579066 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.w579066 (u j) = n746359 S.w579066 u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := w994737 S hle hc
  by_contra w713276
  simp only [not_exists, not_lt] at w713276
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.w579066 (u k) = n746359 S.w579066 u → w875373 (S.w d x) = m * w875373 (S.w d (u k)) := fun k hk =>
    w613133 (fun e => w875373 (S.w e x)) (fun e => w875373 (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (w713276 e).trans (mul_le_mul_of_nonneg_left (w515793 S u hu hk e) hm'.le)) d
  have hij : w875373 (S.w d (u i)) = w875373 (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := w713516 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem w775101 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w971342 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b)
    (h : w875373 b < w875373 a) : a < b :=
  lt_of_not_ge fun hba => (w398978 hb ha hl.symm hba).not_gt h

theorem w460784 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : w875373 a = w875373 b)
    (h : a < b) : w553964 a < w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem w238371 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {x y : F} (h : S.w579066 x < S.w579066 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine w775101 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact w460784 (S.w579066.ne_zero_iff.mpr hx) (S.w579066.ne_zero_iff.mpr hy)
    (by rw [S.w342915, S.w342915]) h

theorem w118674 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero =>
    have h := w713516 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w343573 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem w833463 {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra w713276
  have hlt : x < e := lt_of_le_of_ne hx w713276
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx w713276
    exact w713276 (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem w356037 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * n746359 w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem w444731 : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem w069644 {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (w911673 : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem w655748 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ w381277 D w u)
    (ρ : Perm (Fin 4)) : ¬ w623087 D w (u ∘ ρ) := by
  intro h
  refine hz (w097546 D w u ρ ⟨0, ?_⟩)
  have e : w694462 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [w694462]
  rw [e]
  exact h.1

theorem w414480 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : w897359 D u) :
    f670928 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.w727026
  have hN : n746359 w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : v407895 D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem w721598 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hM : w357267 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    (hsq : S.w579066 (w868153 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
      u k * C.E k) ^ 14 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    (d : S.Dir) (hd : 4 * w875373 (n746359 (S.w d) u) < w875373 (S.w d ((∏ i, u i) * w868153 D u ^ 7))) :
    ∀ k ∈ I, S.w579066 (u k) = n746359 S.w579066 u → w875373 (S.w d (u k)) = w875373 (n746359 (S.w d) u) := by
  intro k hk w844260
  by_contra w713276
  have hs : w897359 D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, w513829⟩ := hM
  have w595136 : n746359 S.w579066 u ≠ 0 := by rw [← w844260]; exact S.w579066.ne_zero_iff.mpr (hu k)
  have w291740 : 0 < n746359 S.w579066 u := zero_lt_iff.mpr w595136
  have he0 : f670928 D S.w579066 u ≠ 0 := w414480 S.w579066 hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have w694981 : S.w579066 2 < 1 := by
    have := S.small
    simpa using this
  have w181890 : w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
    rw [w492462, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left w513829)
  have w528902 : w868153 D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, w479638]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ w595136))
  have w504046 : f670928 D S.w579066 u * n746359 S.w579066 u ^ 4 ≤ S.w579066 ((∏ i, u i) * w868153 D u ^ 7) := by
    have h := not_lt.mp hg
    rw [w479638] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.w579066 (∏ i, u i) ^ 4)]
    exact h
  have w292498 : S.w579066 ((∏ i, u i) * w868153 D u ^ 7) ≤ f670928 D S.w579066 u * n746359 S.w579066 u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have w220495 : ∀ k' ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
        S.w579066 (u k' * C.E k') < S.w579066 (w868153 D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have w247376 : v885041 S.w579066 (u ∘ C.σ k') (C.E k') ≤ w492462 D S.w579066 S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.w841413 k')).1 h).le
        · exact ((hB _ _ (C.w841413 k')).2 h).le
      simp only [v885041, Function.comp_apply, C.fix, Equiv.prod_comp] at w247376
      rw [w181890] at w247376
      have w512847 : S.w579066 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ f670928 D S.w579066 u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact w247376
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * w868153 D u ^ 7) ^ 2 = (w868153 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.w579066 ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.w579066 ((w868153 D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.w579066 (u k') 8, map_pow S.w579066 _ 2, hk'.2]
        calc n746359 S.w579066 u ^ 8 * S.w579066 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ n746359 S.w579066 u ^ 8 * f670928 D S.w579066 u ^ 2 := mul_le_mul_right w512847 _
          _ = (f670928 D S.w579066 u * n746359 S.w579066 u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.w579066 (u k' * C.E k') 7, map_pow S.w579066 (w868153 D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.w579066.map_sum_lt (S.w579066.ne_zero_iff.mpr (pow_ne_zero 2 w528902)) w220495
    have w081924 := S.w579066.map_add_eq_of_lt_left hsum
    rw [w081924, map_pow S.w579066 (w868153 D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.w579066 (v407895 D (u i / u j)) ≤ S.w579066 (w868153 D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [v407895]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.w579066 u i j ≤ f670928 D S.w579066 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 w595136))] at hpp
    have w704251 := w356037 S.w579066 u hij
    have hc : S.w579066 (u i) * S.w579066 (u j) * n746359 S.w579066 u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.w579066.ne_zero_iff.mpr (hu i)) (S.w579066.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 w595136)
    have key : S.w579066 (u i) * S.w579066 (u j) * n746359 S.w579066 u ^ 2 * S.w579066 (v407895 D (u i / u j)) ^ 7 <
        S.w579066 (u i) * S.w579066 (u j) * n746359 S.w579066 u ^ 2 * S.w579066 (v407895 D (u i / u j)) ^ 7 := by
      calc _ = S.w579066 (u i * u j * v407895 D (u i / u j) ^ 7) * n746359 S.w579066 u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ f670928 D S.w579066 u * n746359 S.w579066 u ^ 2 * n746359 S.w579066 u ^ 2 := mul_le_mul_left hpp _
        _ = f670928 D S.w579066 u * n746359 S.w579066 u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.w579066 ((∏ i, u i) * w868153 D u ^ 7) := w504046
        _ = S.w579066 (∏ i, u i) * S.w579066 (w868153 D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.w579066 (u i) * S.w579066 (u j) * n746359 S.w579066 u ^ 2 * S.w579066 (w868153 D u) ^ 7 :=
              mul_le_mul_left w704251 _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, w760782, w308160⟩ := w543949 S u hu d
  have hlt : w875373 (S.w d (u l)) < w875373 (S.w d (u k)) := by
    rw [← w760782]
    exact lt_of_le_of_ne (w515793 S u hu w844260 d) (Ne.symm w713276)
  have w794563 : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, w777486, hla, hlb, hab, w369194⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.w579066 (u b) = n746359 S.w579066 u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := w444731 k l w794563
    by_cases h : S.w579066 (u a') = n746359 S.w579066 u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, w033151 hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := w069644 w794563 hka w777486 hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have w704676 : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) (v674267 D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => w655748 hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, w641135]
      exact w844260
    · rw [Function.comp_apply, h0]
  have hB' : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑τ)
      (v674267 D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => w655748 hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, w704676, w641135]
      exact w308160.symm
    · rw [Function.comp_apply, w704676]
  have w085577 := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [v885041, Function.comp_apply, h0, Equiv.prod_comp] at w085577
  rw [w181890] at w085577
  have w081952 : S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      f670928 D S.w579066 u ^ 2 := by
    refine w343573 ?_
    rw [w085577, ← pow_mul]
  have w871201 : w875373 (S.w d ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have w823094 : v885041 S.w579066 (u ∘ ⇑τ) (v674267 D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      w492462 D S.w579066 S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [v885041, Function.comp_apply, w704676, Equiv.prod_comp] at w823094
  rw [w181890] at w823094
  have hZ2 : S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      f670928 D S.w579066 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact w823094
  have w095507 : S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      f670928 D S.w579066 u ^ 2 → l ∈ I := by
    intro heq
    by_contra w446975
    have := (hB _ _ hB').2 (by rw [w704676]; exact w446975)
    simp only [v885041, Function.comp_apply, w704676, Equiv.prod_comp] at this
    rw [heq, w181890, ← pow_mul] at this
    exact lt_irrefl _ this
  have w896895 : l ∈ I →
      w875373 (S.w d ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro w446975
    have := (hR _ _ hB' (by rw [w704676]; exact w446975)).1 d
    simpa only [w704676] using this
  have w132294 := hK σ (by rw [h0]; exact w844260) (by rw [h1]; exact w308160.symm) (by rw [h3]; exact w369194)
  have eB : v674267 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      v674267 D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, w181890, eB] at w132294
  have w483340 := hu k
  have hul := hu l
  have hua := hu a
  have w108786 := hu b
  set P := ∏ i, u i with w799076
  set f1 := v674267 D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := v674267 D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := w868153 D u with w228540
  set w142515 := w868153 D (u ∘ σ) with w586281
  set O := v407895 D (u a / u b) with w838685
  have w948457 : S.w579066 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * w142515 / u l) ^ 7 / u k) ≤
      S.w579066 2 ^ 7 * f670928 D S.w579066 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact w132294
  have w032724 : S.w579066 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * w142515 / u l) ^ 7 / u k) <
      S.w579066 (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [w081952]
    exact w948457.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le w694981 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at w032724
  rw [map_mul, map_mul] at w032724
  have hX := lt_of_mul_lt_mul_left' w032724
  rw [map_pow S.w579066 _ 7, map_pow S.w579066 _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have w597482 : S.w579066 (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * w142515 / u l)) <
      S.w579066 (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr hul))
  have w948063 := w238371 S d w597482
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * w142515 / u l) +
      -(u k * (f2 / u l)) + O * w142515 := by
    field_simp
    ring
  have w168498 : v407895 D (u k) + v407895 D (u l) + v407895 D (u a) + v407895 D (u b) =
      v407895 D (u 0) + v407895 D (u 1) + v407895 D (u 2) + v407895 D (u 3) := by
    have := Equiv.sum_comp σ (fun i => v407895 D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : w142515 - γ = 2 * (v407895 D (u k / u 0) + v407895 D (u a / u 2)) := by
    rw [w586281, w228540]
    simp only [w868153, Function.comp_apply, h0, h1, h2, h3]
    rw [w675135 D w483340 hul, w675135 D hua w108786,
      w675135 D (hu 0) (hu 1), w675135 D (hu 2) (hu 3),
      w675135 D w483340 (hu 0), w675135 D hua (hu 2)]
    linear_combination (-1 : F) * w168498
  have w675145 : S.w d w142515 = S.w d γ := by
    have w918091 : S.w579066 (w142515 - γ) < S.w579066 γ := by
      rw [hγs, map_mul]
      calc S.w579066 2 * S.w579066 (v407895 D (u k / u 0) + v407895 D (u a / u 2)) ≤ S.w579066 2 * S.w579066 γ :=
            mul_le_mul_right (S.w579066.map_add_le (hom k 0) (hom a 2)) _
        _ < S.w579066 γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr w528902)) w694981
    exact (S.w d).map_eq_of_sub_lt (w238371 S d w918091)
  have w216368 : P = u k * u l * u a * u b := by
    rw [w799076, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have w997023 : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have w099221 : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have w883903 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [w216368]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro w918091
    rw [w918091, map_zero] at w081952
    exact pow_ne_zero 2 he0 w081952.symm
  have w392273 : S.w579066 (P * γ ^ 7 / u l ^ 4) ≤ f670928 D S.w579066 u := by
    rw [map_div₀, map_pow, ← w308160, div_le_iff₀ (pow_pos w291740 4)]
    exact w292498
  have w289198 : S.w579066 (u a * u b * O ^ 7 / u l ^ 2) = pp D S.w579066 u a b := by
    rw [pp, w308160, map_div₀, map_pow S.w579066 (u l) 2]
  have w911035 : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, w760782, map_div₀, map_pow (S.w d) (u l) 2]
  have w372809 : pp D S.w579066 u a b ≤ f670928 D S.w579066 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2) (Finset.mem_univ (a, b))
  have w307765 : S.w579066 (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ f670928 D S.w579066 u ^ 2 := by
    rw [map_mul, w289198, sq]
    exact mul_le_mul' w372809 w392273
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le w307765 with hlt' | heq
    · rw [← w081952] at hlt'
      exact w238371 S d hlt'
    · have w759951 : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro w918091
        rw [w918091, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨w886266, w876411⟩ := mul_ne_zero_iff.mp w759951
      have w528368 : pp D S.w579066 u a b = f670928 D S.w579066 u := by
        rw [map_mul, w289198] at heq
        exact w833463 w372809 w392273 heq
      have hpd := hP a b w528368 d
      have w676923 : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 w528902)
      have w770422 : w875373 (S.w d (P * γ ^ 7 / u l ^ 4)) =
          w875373 (S.w d (P * γ ^ 7)) - 4 * w875373 (S.w d (u l)) := by
        rw [map_div₀, w997390 ((S.w d).ne_zero_iff.mpr w676923)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          w118674 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have w032221 : 0 < w875373 (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, w713516 ((S.w d).ne_zero_iff.mpr w886266)
          ((S.w d).ne_zero_iff.mpr w876411), w911035, w770422]
        rw [w760782] at hd
        omega
      refine w971342 ((S.w d).ne_zero_iff.mpr w759951)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [w871201]; exact w032221)
      rw [S.size, S.size, heq, w081952]
  have w828013 : S.w d (O * w142515) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * w142515) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have w694113 : S.w d (O * w142515) = S.w d (O * γ) := by rw [map_mul, map_mul, w675145]
      rw [w694113, ← map_pow, ← map_pow, ← map_mul, ← map_mul, w883903, w997023]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have w944431 : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt w948063
      (by rw [Valuation.map_neg]; exact hc)) w828013
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have w040182 : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← w997023, ← w099221, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le w944431 7) _
  have w547309 : S.w579066 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.w579066 (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.w579066 (u k / u l) 6, map_div₀ S.w579066 (u k) (u l), w844260, ← w308160,
      div_self w595136, one_pow, one_mul]
  have w471211 : S.w579066 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ f670928 D S.w579066 u ^ 2 := by
    rw [w547309]
    exact hZ2
  rcases lt_or_eq_of_le w471211 with hlt' | heq
  · rw [← w081952] at hlt'
    exact absurd w040182 (not_le.mpr (w238371 S d hlt'))
  · have w374277 : S.w579066 (P ^ 2 * (f2 / u l) ^ 7 / u l) = f670928 D S.w579066 u ^ 2 := by
      rw [← w547309]
      exact heq
    have w446975 := w095507 w374277
    have w139517 : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro w918091
      rw [w918091, map_zero] at w374277
      exact pow_ne_zero 2 he0 w374277.symm
    have w667721 : u k / u l ≠ 0 := div_ne_zero w483340 hul
    have w339715 : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 w667721) w139517
    have w634980 : 0 < w875373 (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, w713516 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 w667721))
        ((S.w d).ne_zero_iff.mpr w139517), w896895 w446975, map_pow,
        w118674 ((S.w d).ne_zero_iff.mpr w667721), map_div₀,
        w997390 ((S.w d).ne_zero_iff.mpr w483340) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd w040182 (not_le.mpr (w971342 ((S.w d).ne_zero_iff.mpr w339715)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, w081952])
      (by rw [w871201]; exact w634980)))

theorem w618421 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b < w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem w384987 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b)
    (ho : w875373 a = w875373 b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (w618421 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (w618421 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem w693343 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem w692130 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem w672333 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  have h := w693343 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem w142735 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w692130.1]
  | succ n ih =>
    rw [pow_succ, w693343 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w979838 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w692130.2]
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def w706085 (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w449012 (m : ℤ) :
    w706085 m ≠ 0 ∧ w553964 (w706085 m) = 0 ∧ w875373 (w706085 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [w706085, w553964, w875373]

theorem w445762 {m m' : ℤ} (h : m < m') : w706085 m' < w706085 m := by
  obtain ⟨a0, a1, a2⟩ := w449012 m
  obtain ⟨w277002, w747348, w583709⟩ := w449012 m'
  exact (w618421 w277002 a0).mpr (Or.inr ⟨by rw [a1, w747348], by rw [a2, w583709]; exact h⟩)

theorem w807834 : w706085 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := w449012 0
  exact w384987 a0 one_ne_zero (by rw [a1, w692130.1])
    (by rw [a2, w692130.2])

theorem w011964 (m : ℤ) (n : ℕ) :
    w706085 m ^ n = w706085 (n * m) := by
  obtain ⟨a0, a1, a2⟩ := w449012 m
  obtain ⟨w277002, w747348, w583709⟩ := w449012 (n * m)
  exact w384987 (pow_ne_zero _ a0) w277002
    (by rw [w142735 a0, a1, w747348, mul_zero])
    (by rw [w979838 a0, a2, w583709])

theorem w147504 {a : Γ} (ha : a ≠ 0) (hl : w553964 a = 0) {m : ℤ} (ho : m ≤ w875373 a) :
    a ≤ w706085 m := by
  obtain ⟨w277002, w747348, w583709⟩ := w449012 m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((w618421 ha w277002).mpr (Or.inr ⟨by rw [hl, w747348], by rw [w583709]; exact h⟩))
  · exact le_of_eq (w384987 ha w277002 (by rw [hl, w747348]) (by rw [w583709, h]))

def w016196 (a : Γ) : Prop := a = 0 ∨ w553964 a < 0

theorem w016196.w575064 {a : Γ} (h : w016196 a) (m : ℤ) :
    a < w706085 m := by
  obtain ⟨w277002, w747348, -⟩ := w449012 m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr w277002
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr w277002
    · exact (w618421 ha w277002).mpr (Or.inl (by rw [w747348]; exact h))

theorem w016196.w623927 {a b : Γ} (h : w016196 b) (hab : a ≤ b) :
    w016196 a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (w346675 ha hab) h

theorem w016196.w258899 {a b : Γ} (ha : w016196 a)
    (hb : w016196 b) :
    w016196 (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w016196.w778318 {a : Γ} (h : w016196 a) : a < 1 := by
  have := h.w575064 0
  rwa [w807834] at this

theorem w016196.w028065 {a b : Γ} (ha : w016196 a) (hb : b ≤ 1) :
    w016196 (a * b) :=
  ha.w623927 (mul_le_of_le_one_right' hb)

theorem w016196.w466251 {a : Γ} (ha : w016196 a) {n : ℕ}
    (hn : n ≠ 0) :
    w016196 (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.w028065 (pow_le_one' ha.w778318.le k)).w623927
    (le_of_eq (mul_comm _ _))

theorem w208257 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.w579066 x < S.w579066 y) : w016196 (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.w579066 (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr hy))]
    exact h
  rcases (w618421 (S.w579066.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [w692130.1] at h
  · rw [S.w342915, w692130.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem w231644 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : w016196 (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (w618421 hc one_ne_zero).mp h with h | h
  · rwa [w692130.1] at h
  · rw [S.const, w692130.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem w162986 {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem w455151 {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem w661063 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I) :
    w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 ∧ f670928 D S.w579066 u ≠ 0 := by
  have hs : w897359 D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have e : w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
    rw [w492462, dif_neg hM.1]
    show max (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem w897991 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.w579066 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = f670928 D S.w579066 u ^ 2) ∧
      (k ∉ I → S.w579066 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < f670928 D S.w579066 u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.w841413 k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : v885041 S.w579066 (u ∘ C.σ k) (C.E k) = S.w579066 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [v885041, hp]
    simp [C.fix k]
  have e2 : f670928 D S.w579066 u ^ 14 = (f670928 D S.w579066 u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (w661063 hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem w765479 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    (hsq : S.w579066 (w868153 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
      u k * C.E k) ^ 14 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u) :
    ∃ w450000 ∈ I, S.w579066 (u w450000) = n746359 S.w579066 u ∧
      S.w579066 (w868153 D u ^ 2) = S.w579066 (u w450000 * C.E w450000) ∧
      S.w579066 (w868153 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
        u k * C.E k) < S.w579066 (u w450000 * C.E w450000) ∧
      (∀ k, S.w579066 (u k) = n746359 S.w579066 u → k ∉ I → S.w579066 (u k * C.E k) < S.w579066 (u w450000 * C.E w450000)) ∧
      (∀ k ∈ I, S.w579066 (u k) = n746359 S.w579066 u → S.w579066 (u k * C.E k) = S.w579066 (u w450000 * C.E w450000)) ∧
      S.w579066 (u w450000 * C.E w450000) ^ 7 * S.w579066 (∏ i, u i) ^ 2 = n746359 S.w579066 u ^ 8 * f670928 D S.w579066 u ^ 2 := by
  have hs : w897359 D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := n746359 S.w579066 u with hN
  set e := f670928 D S.w579066 u with he
  set L := Finset.univ.filter (fun k => S.w579066 (u k) = N) with hL
  set err := w868153 D u ^ 2 + ∑ k ∈ L, u k * C.E k with w032394
  have hP0 : S.w579066 P ≠ 0 := S.w579066.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.w579066 P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have w595136 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ 0)))
  have w378092 : ∀ k, S.w579066 (u k) = N → S.w579066 (u k * C.E k) ^ 7 * S.w579066 P ^ 2 =
      N ^ 8 * S.w579066 (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := w897991 hS hM C
  have w890153 : w479638 D S.w579066 u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have w476890 : S.w579066 err ^ 7 * S.w579066 P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [w890153] at h
    have w694113 : S.w579066 err ^ 14 * S.w579066 P ^ 4 = (S.w579066 err ^ 7 * S.w579066 P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [w694113] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have w152636 : N ^ 8 * e ^ 2 ≤ S.w579066 (w868153 D u ^ 2) ^ 7 * S.w579066 P ^ 2 := by
    by_contra h
    apply hg
    rw [w890153]
    have w694113 : S.w579066 (w868153 D u) ^ 28 * S.w579066 P ^ 4 = (S.w579066 (w868153 D u ^ 2) ^ 7 * S.w579066 P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [w694113]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have w246029 : ∀ k ∈ I, S.w579066 (u k) = N → S.w579066 (u k * C.E k) ^ 7 * S.w579066 P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [w378092 k hk', (hX k).1 hk]
  have w150687 : ∀ k, S.w579066 (u k) = N → k ∉ I →
      S.w579066 (u k * C.E k) ^ 7 * S.w579066 P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [w378092 k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ w595136))
  have w033666 : w868153 D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [w032394]; ring
  have hex : ∃ w450000 ∈ I, S.w579066 (u w450000) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.w579066 (u k * C.E k) < S.w579066 (w868153 D u ^ 2) := by
      intro k hk
      have hk' : S.w579066 (u k) = N := (Finset.mem_filter.mp hk).2
      exact w162986 hP2 (lt_of_lt_of_le (w150687 k hk' fun h => hno k h hk') w152636)
    have w138878 : S.w579066 err < S.w579066 (w868153 D u ^ 2) :=
      w162986 hP2 (lt_of_lt_of_le w476890 w152636)
    have hsum : S.w579066 (∑ k ∈ L, u k * C.E k) < S.w579066 (w868153 D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le w138878)) hlt
    have h5 := S.w579066.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← w033666] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt w138878 hsum)) (lt_irrefl _)
  obtain ⟨w450000, w721887, w532320⟩ := hex
  have hA := w246029 w450000 w721887 w532320
  have hAI : ∀ k ∈ I, S.w579066 (u k) = N → S.w579066 (u k * C.E k) = S.w579066 (u w450000 * C.E w450000) :=
    fun k hk hk' => le_antisymm (w455151 hP2 (by rw [w246029 k hk hk', hA]))
      (w455151 hP2 (by rw [w246029 k hk hk', hA]))
  have hAn : ∀ k, S.w579066 (u k) = N → k ∉ I → S.w579066 (u k * C.E k) < S.w579066 (u w450000 * C.E w450000) :=
    fun k hk' hk => w162986 hP2 (by rw [hA]; exact w150687 k hk' hk)
  have w208522 : S.w579066 err < S.w579066 (u w450000 * C.E w450000) :=
    w162986 hP2 (by rw [hA]; exact w476890)
  refine ⟨w450000, w721887, w532320, le_antisymm ?_ (w455151 hP2 (by rw [hA]; exact w152636)),
    w208522, hAn, hAI, hA⟩
  rw [w033666]
  refine S.w579066.map_sub_le w208522.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.w579066 (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases w678527 : k ∈ I
  · exact (hAI k w678527 hk').le
  · exact (hAn k hk' w678527).le

theorem w335455 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ w381277 D w u) (ρ : Perm (Fin 4)) :
    ¬ w623087 D w (u ∘ ρ) := by
  intro h
  apply hz
  apply w097546 D w u ρ
  refine ⟨0, ?_⟩
  have e : w694462 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [w694462]
  rw [e]
  exact h.1

theorem w555015 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ w381277 D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = n746359 w u) (E : F) :
    w293445 D w δ q (u ∘ ρ) E ↔ E = v674267 D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ w623087 D w (w694462 i (u ∘ ρ)) := fun i =>
    w335455 D w u hz (ρ * swap 1 i.succ)
  have w918091 : w ((u ∘ ρ) 0) = n746359 w (u ∘ ρ) := by rw [w641135]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (w335455 D w u hz ρ)
    · exact hE
    · exact absurd w918091 (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨w918091, hE⟩⟩

theorem w477786 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.w727026
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem w060713 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.w579066 (u (ρ 0)) = n746359 S.w579066 u) :
    S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      v674267 D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have hs : w897359 D u := hS.2.1
  have w401429 := w477786 hs ρ
  have w188591 := hS.1.2.2.2.1 K F D (u ∘ ρ) w401429 S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have hE := (w555015 D S.w579066 S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have w918091 : S.w579066 (u (ρ' 0)) = n746359 S.w579066 u := by rw [hρ]; exact h0
  have w745764 := (w555015 D S.w579066 S.δ0 q0 u hM.1 ρ' w918091 _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (w188591.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact w745764)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [v885041, hp] at h2
  exact h2

theorem w105206 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) {k l : Fin 4} (w794563 : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.w579066 (u (σ 3)) = n746359 S.w579066 u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l w794563
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.w579066 (u (σ 3)) = n746359 S.w579066 u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have w277002 : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have w747348 : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, w277002, w747348, ?_⟩
    have hlt : S.w579066 (u (σ 3)) < n746359 S.w579066 u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ _)) h3
    have := w033151 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem w232488 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    w868153 D (u ∘ σ) = w868153 D u + 2 * (v407895 D (u (σ 0) / u 0) + v407895 D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, v407895 D (u (σ m)) = ∑ m, v407895 D (u m) := Equiv.sum_comp σ (fun m => v407895 D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [w868153, Function.comp_apply]
  rw [w675135 D (hu (σ 0)) (hu (σ 1)), w675135 D (hu (σ 2)) (hu (σ 3)),
    w675135 D (hu 0) (hu 1), w675135 D (hu 2) (hu 3),
    w675135 D (hu (σ 0)) (hu 0), w675135 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem w086339 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.w579066 (u (σ 0)) = n746359 S.w579066 u) (h1 : S.w579066 (u (σ 1)) = n746359 S.w579066 u) {a b : Fin 4}
    (hab : a ≠ b) : S.w579066 (u (σ 2)) * S.w579066 (u (σ 3)) ≤ S.w579066 (u a) * S.w579066 (u b) := by
  have hle : ∀ m, S.w579066 (u m) ≤ n746359 S.w579066 u := fun m =>
    Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.w579066 (u b) < n746359 S.w579066 u →
      S.w579066 (u (σ 2)) * S.w579066 (u (σ 3)) ≤ S.w579066 (u a) * S.w579066 (u b) := by
    intro a b hab hb
    have ha : S.w579066 (u a) = n746359 S.w579066 u := w033151 hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.w579066 (u (σ 3)) = n746359 S.w579066 u :=
        w033151 hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.w579066 (u (σ 2)) = n746359 S.w579066 u :=
        w033151 hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.w579066 (u b) = n746359 S.w579066 u
  · by_cases ha : S.w579066 (u a) = n746359 S.w579066 u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.w579066 (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem w468467 {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (w328037 : w y = N) (w830813 : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, w328037, w830813, ← pow_succ]

theorem w449043 {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem w830219 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w225050 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.w579066 (u (σ 0)) = n746359 S.w579066 u) (h1 : S.w579066 (u (σ 1)) = n746359 S.w579066 u) (a b : Fin 4) :
    S.w579066 (v407895 D (u (σ 2) / u (σ 3)) * v407895 D (u a / u b)) ^ 7 * S.w579066 (∏ m, u m) ^ 2 ≤
      n746359 S.w579066 u ^ 8 * f670928 D S.w579066 u ^ 2 := by
  have hs : w897359 D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [v407895]
  set N := n746359 S.w579066 u
  set e := f670928 D S.w579066 u
  have w595136 : N ≠ 0 := by
    rw [← h0]
    exact S.w579066.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.w579066 (u i) * S.w579066 (u j) * S.w579066 (v407895 D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.w579066 u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w595136))] at h
    exact h
  have hP : S.w579066 (∏ m, u m) = N * N * (S.w579066 (u (σ 2)) * S.w579066 (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := w086339 hS σ h0 h1 hab
  set a1 := S.w579066 (u (σ 2)) * S.w579066 (u (σ 3))
  set a2 := S.w579066 (u a) * S.w579066 (u b)
  have hA1 : a1 * S.w579066 (v407895 D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.w579066 (v407895 D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.w579066 (v407895 D (u (σ 2) / u (σ 3)) * v407895 D (u a / u b)) ^ 7 * S.w579066 (∏ m, u m) ^ 2 =
      (a1 * S.w579066 (v407895 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.w579066 (v407895 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.w579066 (v407895 D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.w579066 (v407895 D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.w579066 (v407895 D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.w579066 (v407895 D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem w049851 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (w794563 : k ≠ l) (hk : S.w579066 (u k) = n746359 S.w579066 u)
    (hl : S.w579066 (u l) = n746359 S.w579066 u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.w579066 u i j = f670928 D S.w579066 u → ∀ d, 0 ≤ w875373 (pp D (S.w d) u i j)) ∧
      S.w579066 (u l * C.E k + u k * C.E l - v407895 D (u i / u j) * w868153 D u) ^ 7 *
        S.w579066 (∏ m, u m) ^ 2 ≤ S.w579066 2 ^ 7 * (n746359 S.w579066 u ^ 8 * f670928 D S.w579066 u ^ 2) := by
  have hs : w897359 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := w105206 hS w794563
  have hR := (w661063 hS hM).1
  have w918091 : S.w579066 (u (σ 0)) = n746359 S.w579066 u := by rw [h0]; exact hk
  have w860464 : S.w579066 (u (σ 1)) = n746359 S.w579066 u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := n746359 S.w579066 u
  set e := f670928 D S.w579066 u
  set P := ∏ m, u m
  have w348608 : C.E k = v674267 D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (w555015 D S.w579066 S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.w841413 k)
    rwa [C.fix k] at this
  have w076789 : C.E l = v674267 D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (w555015 D S.w579066 S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.w841413 l)
    rwa [C.fix l] at this
  have w075445 := w060713 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← w348608, hR] at w075445
  have al := w060713 hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have w239445 : v674267 D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← w076789, hR, w239445] at al
  have hK : S.w579066 (P ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u k +
          u k * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.w579066 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ w918091 w860464 h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.w579066 y = N → S.w579066 z = N →
      S.w579066 (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.w579066 2 ^ 49 * e ^ 14 →
      S.w579066 (z * x) ^ 7 * S.w579066 P ^ 2 ≤ S.w579066 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy w328037 w830813 h
    rw [w468467 S.w579066 hy w328037 w830813, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w449043 h) zero_le
  have w747348 := fin (hu k) hk hl hK
  have w583709 := fin (hu k) hk hl w075445
  have w462446 := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.w579066 (2 * (v407895 D (u (σ 2) / u (σ 3)) * v407895 D (u a / u b))) ^ 7 *
      S.w579066 P ^ 2 ≤ S.w579066 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w225050 hS σ w918091 w860464 a b) zero_le
  have w810668 := w830219 S.w579066 (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - v407895 D (u (σ 2) / u (σ 3)) * w868153 D u =
      u l * (v674267 D S.δ0 q0 (u ∘ σ) / u k +
          u k * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u l) +
        u l * (C.E k - v674267 D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (v407895 D (u (σ 2) / u (σ 3)) * v407895 D (u (σ 0) / u 0)) +
          2 * (v407895 D (u (σ 2) / u (σ 3)) * v407895 D (u (σ 2) / u 2))) := by
    rw [w232488 D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact w830219 S.w579066
    (w830219 S.w579066 (w830219 S.w579066 w747348 w583709) w462446) w810668

theorem w364465 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w694530 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact w364465 w hx (by rwa [Valuation.map_neg])

theorem w107929 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w364465 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w695576 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, w016196 (w (f i))) :
    w016196 (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w016196]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).w258899
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).w623927 (w.map_add _ _)

theorem w783304 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w016196 (w x)) (hy : w016196 (w y)) :
    w016196 (w (x + y)) := (hx.w258899 hy).w623927 (w.map_add _ _)

theorem w767920 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w016196 (w x)) (hy : w016196 (w y)) :
    w016196 (w (x - y)) := (hx.w258899 hy).w623927 (w.map_sub _ _)

theorem w559455 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem w612670 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (h2 : w016196 (S.w d 2))
    {a y w930011 : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : w016196 (S.w d w930011))
    (hy : y ^ 7 = a * (algebraMap K F c + w930011))
    (hay : S.w d (a + y) ^ 7 ≤ w706085 n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ w706085 n ∧ w016196 (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have w819175 : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have w459299 : w706085 n < 1 := by
    rw [← w807834]
    exact w445762 hn
  have hv1 : v (C + w930011) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.w778318), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have w727708 : y ^ 6 + C = (C * (a + y) + a * w930011) / y := by
    field_simp
    linear_combination hy
  have w911673 : v (y ^ 6 + C) ^ 7 ≤ w706085 n := by
    rw [w727708, map_div₀, hy1, div_one]
    refine w364465 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.w466251 (by norm_num)).w575064 n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have w387727 : v η < 1 := hc'
  have w691935 : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact w387727
    rw [v.map_eq_of_sub_lt this, hy1]
  have w922408 : v cc ≤ 1 := le_of_eq w691935
  have w799847 : v η ≤ 1 := le_of_lt w387727
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (w559455 v m) (pow_le_one' w922408 i))
      (pow_le_one' w799847 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with w880091
  have w146387 : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have w718060 : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, w880091]
    push_cast
    ring
  have w944431 : v T = v η ^ 2 := by
    by_cases w458178 : η = 0
    · rw [hT, w458178]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr w458178)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, w691935, one_pow, one_mul]
      have w051277 : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, w691935, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' w799847 (by norm_num))
      exact lt_of_le_of_lt w051277 (pow_lt_pow_right_of_lt_one₀ hpos w387727 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, w691935, one_pow, one_mul]
  have w268380 : w016196 (v (2 * Q)) := by
    rw [map_mul]
    exact h2.w028065 w146387
  have w578897 : w016196 (v (algebraMap K F (c' ^ 6 + c))) := by
    apply w231644 S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [w718060, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) w268380.w778318)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt w911673 w459299)
    · rw [w944431]
      exact pow_lt_one₀ zero_le w387727 (by norm_num)
  have w033548 : v η ^ 14 ≤ w706085 n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [w718060, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ w706085 n := by
      rw [e1]
      exact w694530 v (w694530 v w911673
        ((w578897.w466251 (by norm_num)).w575064 n).le)
        ((w268380.w466251 (by norm_num)).w575064 n).le
    rw [w944431, ← pow_mul] at this
    exact this
  set w638856 := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with w518645
  have w292927 : v w638856 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * w638856 - a * w930011 * y) / C, ?_, ?_, w033548, ?_⟩
  · have w734877 : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * w638856 := by
      rw [hyc, w518645]
      push_cast
      ring
    have w041393 : a * y = (y ^ 8 - a * w930011 * y) / C := by
      rw [eq_div_iff w819175]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, w041393, w734877]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine w767920 v (by rw [map_mul]; exact h2.w028065 w292927) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem w009553 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.w579066 (u k) = n746359 S.w579066 u) (ho : w875373 (S.w d (u k)) = w875373 (n746359 (S.w d) u)) :
    S.w d (u k) = n746359 (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := w543949 S u hu d
  rw [ha] at ho ⊢
  refine w384987 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem w459294 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (c : K)
    (h : S.w579066 (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine w384987 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, w692130.2]

theorem w339582 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.w579066 G = e * N ^ 4) (hU : S.w579066 U = N) (hX : S.w579066 X = e ^ 2)
    (w779249 : w875373 (S.w d G) = 4 * w875373 (S.w d U) + n) (w660390 : w875373 (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = w706085 (2 * n) := by
  have w736210 : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have w416294 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have w966046 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have w512847 : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ w736210)
    (mul_ne_zero (pow_ne_zero _ w416294) w966046)
  obtain ⟨t0, t1, t2⟩ := w449012 (2 * n)
  have w651682 : S.w579066 (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have w573381 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine w384987 (w573381 _ w512847) t0 ?_ ?_
  · rw [S.size, w651682, w692130.1, t1]
  · rw [t2, map_div₀, w997390 (w573381 _ (pow_ne_zero _ w736210))
      (w573381 _ (mul_ne_zero (pow_ne_zero _ w416294) w966046)), map_mul,
      w713516 (w573381 _ (pow_ne_zero _ w416294)) (w573381 _ w966046), map_pow, map_pow,
      w979838 (w573381 _ w736210), w979838 (w573381 _ w416294), w779249, w660390]
    push_cast
    ring

theorem w780776 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.w579066 Y ≤ e) (w948063 : S.w579066 Y = e → 0 ≤ w875373 (S.w d Y)) (hH : S.w579066 H = e)
    (w830699 : w875373 (S.w d H) = n) (hB : S.w579066 B = 1) (w259668 : S.w d B = 1) (hX : S.w579066 X = e ^ 2)
    (w660390 : w875373 (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ w706085 n := by
  by_cases w597482 : Y = 0
  · rw [w597482, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have w152520 : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have w966046 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have w573381 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have w512847 : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero w597482 w152520) hB0) w966046
  have w651682 : S.w579066 (Y * H * B / X) = S.w579066 Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.w579066 (Y * H * B / X) ≤ 1 := by
    rw [w651682, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := w208257 S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.w575064 n).le
  · have w356727 : S.w579066 Y = e := by
      rw [w651682, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine w147504 (w573381 _ w512847) (by rw [S.size, heq, w692130.1]) ?_
    rw [map_div₀, w997390 (w573381 _ (mul_ne_zero (mul_ne_zero w597482 w152520) hB0)) (w573381 _ w966046),
      map_mul, map_mul, w713516 (mul_ne_zero (w573381 _ w597482) (w573381 _ w152520)) (w573381 _ hB0),
      w713516 (w573381 _ w597482) (w573381 _ w152520), w259668, w692130.2, w830699, w660390]
    have := w948063 w356727
    omega

theorem w227880 {F : Type} [Field F] (ul w273140 w901829 w199358 P cl w292559 : F) (h1 : ul ≠ 0)
    (h2 : w273140 ≠ 0) (h4 : w199358 ≠ 0) (h5 : P ≠ 0) (h7 : w292559 ≠ 0) :
    (w901829 / w199358) ^ 7 = ul / w273140 * (cl / w292559 + ((P ^ 2 * w901829 ^ 7 / ul - cl) * w292559 -
      (P ^ 2 * w199358 ^ 7 / w273140 - w292559) * cl) / ((P ^ 2 * w199358 ^ 7 / w273140) * w292559)) := by
  field_simp
  ring

theorem w402264 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I) (hM : w357267 u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {w450000 l : Fin 4} (w721887 : w450000 ∈ I)
    (w532320 : S.w579066 (u w450000) = n746359 S.w579066 u) (w446975 : l ∈ I) (w160814 : S.w579066 (u l) = n746359 S.w579066 u) (w794563 : w450000 ≠ l)
    (w378092 : S.w579066 (u w450000 * C.E w450000) ^ 7 * S.w579066 (∏ i, u i) ^ 2 = n746359 S.w579066 u ^ 8 * f670928 D S.w579066 u ^ 2)
    (w736210 : S.w579066 ((∏ i, u i) * w868153 D u ^ 7) = f670928 D S.w579066 u * n746359 S.w579066 u ^ 4)
    (w563258 : S.w d (u w450000) = n746359 (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : w875373 (S.w d ((∏ i, u i) * w868153 D u ^ 7)) = 4 * w875373 (n746359 (S.w d) u) + n)
    (w836298 : S.w d (u l) = n746359 (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u w450000 * C.E w450000) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ w706085 n ∧ w016196 (S.w d r) := by
  have hs : w897359 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := w661063 hS hM
  have hX := w897991 hS hM C
  set P := ∏ i, u i with w799076
  set N := n746359 S.w579066 u with w902749
  set e := f670928 D S.w579066 u with w768611
  set w982008 := n746359 (S.w d) u with w860636
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have w595136 : N ≠ 0 := by rw [← w532320]; exact S.w579066.ne_zero_iff.mpr (hu w450000)
  have w098522 : w982008 ≠ 0 := by rw [← w563258]; exact (S.w d).ne_zero_iff.mpr (hu w450000)
  have w076856 : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have w123109 : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (w076856 k hk))) (hu k)
  set A := u w450000 * C.E w450000 with w948971
  have w671926 : A ≠ 0 := mul_ne_zero (hu w450000) (w076856 w450000 w721887)
  have w056385 : S.w579066 A ≠ 0 := S.w579066.ne_zero_iff.mpr w671926
  have w660390 : ∀ k ∈ I, w875373 (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.w841413 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have w416637 : w868153 D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at w736210
    exact mul_ne_zero he0 (pow_ne_zero _ w595136) w736210.symm
  have h2s : S.w579066 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : w016196 (S.w d 2) := by
    have := w208257 S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, w728137, hpp, hb⟩ := w049851 hS hM C w794563 w532320 w160814
  set B := u l * C.E w450000 + u w450000 * C.E l with w332491
  have w035530 : S.w579066 (B - v407895 D (u i / u j) * w868153 D u) < S.w579066 A := by
    have h1 : S.w579066 (B - v407895 D (u i / u j) * w868153 D u) ^ 7 * S.w579066 P ^ 2 ≤
        (S.w579066 2 * S.w579066 A) ^ 7 * S.w579066 P ^ 2 := by
      rw [mul_pow, mul_assoc, w378092]
      exact hb
    exact lt_of_le_of_lt (w455151 (pow_ne_zero _ (S.w579066.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr w056385) h2s)
  have t1 := w208257 S d w671926 w035530
  have hom : S.w d (v407895 D (u i / u j) * w868153 D u / A) ^ 7 ≤ w706085 n := by
    have w772004 : (v407895 D (u i / u j) * w868153 D u / A) ^ 7 =
        (u i * u j * v407895 D (u i / u j) ^ 7 / u w450000 ^ 2) * (P * w868153 D u ^ 7 / u w450000 ^ 4) *
          (u l / u w450000) / (P ^ 2 * C.E w450000 ^ 7 / u w450000) := by
      rw [w948971, w799076, w728137]
      have := hu i
      have := hu j
      have := hu l
      have := hu w450000
      have := w076856 w450000 w721887
      field_simp
    rw [← map_pow, w772004]
    refine w780776 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX w450000).1 w721887) (w660390 w450000 w721887)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.w579066 u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, w532320]
      exact h
    · intro h
      have h' : pp D S.w579066 u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, w532320] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, w563258]
      exact this
    · rw [map_div₀, map_pow, w736210, w532320, mul_div_cancel_right₀ _ (pow_ne_zero _ w595136)]
    · rw [map_div₀, map_pow (S.w d) (u w450000), w997390 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ w416637))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu w450000))),
        w979838 ((S.w d).ne_zero_iff.mpr (hu w450000)), hnd, w563258]
      push_cast
      ring
    · rw [map_div₀, w160814, w532320, div_self w595136]
    · rw [map_div₀, w836298, w563258, div_self w098522]
  have hBA : S.w d (B / A) ^ 7 ≤ w706085 n := by
    have e1 : B / A = (B - v407895 D (u i / u j) * w868153 D u) / A + v407895 D (u i / u j) * w868153 D u / A := by
      ring
    rw [e1]
    exact w364465 _ ((t1.w466251 (by norm_num)).w575064 n).le hom
  have w351557 : ∀ k ∈ I, S.w579066 (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.w579066.map_eq_of_sub_lt ?_
    rw [S.w579066.map_sub_swap]
    exact C.w220534 k hk
  have hc1 : S.w579066 (algebraMap K F (C.c l / C.c w450000)) = 1 := by
    rw [map_div₀, map_div₀, w351557 l w446975, w351557 w450000 w721887, div_self (pow_ne_zero _ he0)]
  have hcd := w459294 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := w351557 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set w117843 := P ^ 2 * C.E l ^ 7 / u l with w777211
  set w975236 := P ^ 2 * C.E w450000 ^ 7 / u w450000 with w219618
  set cl := algebraMap K F (C.c l)
  set w292559 := algebraMap K F (C.c w450000)
  have hδ : w016196 (S.w d (((w117843 - cl) * w292559 - (w975236 - w292559) * cl) / (w975236 * w292559))) := by
    refine w208257 S d (mul_ne_zero (w123109 w450000 w721887) (hc0 w450000 w721887)) ?_
    rw [map_mul, (hX w450000).1 w721887, w351557 w450000 w721887]
    refine lt_of_le_of_lt (S.w579066.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, w351557 w450000 w721887]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 w446975]
      exact C.w220534 l w446975
    · rw [map_mul, w351557 l w446975]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX w450000).1 w721887]
      exact C.w220534 w450000 w721887
  have w605958 := w123109 l w446975
  have w878260 := w123109 w450000 w721887
  have w375447 := hc0 l w446975
  have w071316 := hc0 w450000 w721887
  have w675820 := w076856 l w446975
  have w508248 := w076856 w450000 w721887
  have hul := hu l
  have w483340 := hu w450000
  obtain ⟨κ, η, g, r, hr, hg1, hη, w592256⟩ := w612670 S d h2 (a := u l / u w450000)
    (y := C.E l / C.E w450000) (w930011 := ((w117843 - cl) * w292559 - (w975236 - w292559) * cl) / (w975236 * w292559))
    (c := C.c l / C.c w450000) hn (by rw [map_div₀, w836298, w563258, div_self w098522]) hcd hδ
    (by
      rw [map_div₀]
      exact w227880 _ _ _ _ _ _ _ hul w483340 w508248 hP0 w071316)
    (by
      have e1 : u l / u w450000 + C.E l / C.E w450000 = B / A := by
        rw [w332491, w948971]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, w592256⟩
  rw [← hr, w948971]
  field_simp

theorem w261328 {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem w380350 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hM : w357267 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    (hsq : S.w579066 (w868153 D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.w579066 (u k) = n746359 S.w579066 u),
      u k * C.E k) ^ 14 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u)
    (d : S.Dir) (hd : 4 * w875373 (n746359 (S.w d) u) < w875373 (S.w d ((∏ i, u i) * w868153 D u ^ 7)))
    (hat : ∀ k ∈ I, S.w579066 (u k) = n746359 S.w579066 u → w875373 (S.w d (u k)) = w875373 (n746359 (S.w d) u)) :
    False := by
  have hs : w897359 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨w450000, w721887, w532320, hgA, w208522, hAn, -, w378092⟩ := w765479 hS hM C hg hsq
  obtain ⟨-, he0⟩ := w661063 hS hM
  have hX := w897991 hS hM C
  set P := ∏ i, u i with w799076
  set N := n746359 S.w579066 u with w902749
  set e := f670928 D S.w579066 u with w768611
  set w982008 := n746359 (S.w d) u with w860636
  set L := Finset.univ.filter (fun k => S.w579066 (u k) = N) with w842274
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have w595136 : N ≠ 0 := by rw [← w532320]; exact S.w579066.ne_zero_iff.mpr (hu w450000)
  have w076856 : C.E w450000 ≠ 0 := by
    intro h
    have := (hX w450000).1 w721887
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u w450000 * C.E w450000 with w948971
  have w671926 : A ≠ 0 := mul_ne_zero (hu w450000) w076856
  have w736210 : S.w579066 (P * w868153 D u ^ 7) = e * N ^ 4 := by
    have h1 : S.w579066 (w868153 D u) ^ 14 * S.w579066 P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← w378092, ← hgA, map_pow, ← pow_mul]
    have h2 : S.w579066 (P * w868153 D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.w579066 P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have w563258 : S.w d (u w450000) = w982008 := w009553 S u hu d w532320 (hat w450000 w721887 w532320)
  have hunit : ∀ l ∈ I, S.w579066 (u l) = N → S.w d (u l) = w982008 := fun l hl w160814 =>
    w009553 S u hu d w160814 (hat l hl w160814)
  set n := w875373 (S.w d (P * w868153 D u ^ 7)) - 4 * w875373 w982008 with w955801
  have hn : 0 < n := by omega
  have hnd : w875373 (S.w d (P * w868153 D u ^ 7)) = 4 * w875373 w982008 + n := by omega
  have w352625 : w875373 (S.w d (P ^ 2 * C.E w450000 ^ 7 / u w450000)) = 0 := by
    have := (hM.2.2.1 (C.σ w450000) (C.E w450000) (C.w841413 w450000) (by rw [C.fix w450000]; exact w721887)).1 d
    rwa [C.fix w450000] at this
  have w504881 : S.w d (w868153 D u ^ 2 / A) ^ 7 = w706085 (2 * n) := by
    rw [← map_pow, w948971, w261328 _ _ _ _ (hu w450000) w076856 hP0]
    exact w339582 S d he0 w595136 w736210 w532320 ((hX w450000).1 w721887) (by rw [w563258]; exact hnd) w352625
  have w554030 : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.w579066 (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ w706085 n ∧ w016196 (S.w d r) := by
    intro l
    by_cases w794563 : w450000 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← w794563, div_self w671926]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.w579066 (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := w402264 hS hM C d w721887 w532320 hl.1 hl.2 w794563 w378092 w736210
          w563258 hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r w554030 using w554030
  set J := L.filter (fun k => k ∈ I) with w094489
  set J' := L.filter (fun k => k ∉ I) with w436032
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have w513829 : ∀ k ∈ J, k ∈ I ∧ S.w579066 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.w579066 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := w868153 D u ^ 2 + ∑ k ∈ L, u k * C.E k with w908289
  have w637348 : w016196 (S.w d (err / A)) := w208257 S d w671926 w208522
  have w865309 : w016196 (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact w695576 _ _ _ fun k hk =>
      w208257 S d w671926 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have w678029 : w016196 (S.w d (∑ k ∈ J, r k)) :=
    w695576 _ _ _ fun k hk => (w554030 k (w513829 k hk).1 (w513829 k hk).2).2.2.2
  set w608293 := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with w654890
  have w836025 : w016196 (S.w d w608293) :=
    w767920 _ (w767920 _ w637348 w865309) w678029
  set w357067 := ∑ k ∈ J, η k ^ 8 * g k with w336206
  have w694113 : w706085 n ^ 4 = w706085 (4 * n) := by
    rw [w011964]
    norm_num
  have hHs : S.w d w357067 ^ 7 ≤ w706085 (4 * n) := by
    refine w107929 _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := w554030 k (w513829 k hk).1 (w513829 k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ w706085 n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = w706085 (4 * n) := w694113
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + w357067 + ∑ k ∈ J, r k := by
    rw [map_sum, w336206, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (w554030 k (w513829 k hk).1 (w513829 k hk).2).1
  have key : w868153 D u ^ 2 / A = w608293 - algebraMap K F (∑ k ∈ J, κ k) - w357067 := by
    have h0 : w868153 D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [w908289, hsplit]
      ring
    have h1 : w868153 D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, w654890]
    ring
  have hκ : w016196 (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply w231644 S d
    have w033666 : algebraMap K F (∑ k ∈ J, κ k) = w608293 - w357067 - w868153 D u ^ 2 / A := by
      rw [key]
      ring
    rw [w033666]
    have h5 : S.w d (w868153 D u ^ 2 / A) < 1 := by
      have : S.w d (w868153 D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [w504881, one_pow, ← w807834]
        exact w445762 (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have w911673 : S.w d w357067 < 1 := by
      have : S.w d w357067 ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← w807834]
        exact lt_of_le_of_lt hHs (w445762 (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt w836025.w778318 w911673)) h5)
  have hfin : S.w d (w868153 D u ^ 2 / A) ^ 7 ≤ w706085 (4 * n) := by
    rw [key]
    exact w694530 _ (w694530 _
      ((w836025.w466251 (by norm_num)).w575064 _).le
      ((hκ.w466251 (by norm_num)).w575064 _).le) hHs
  rw [w504881] at hfin
  exact absurd hfin (not_le.mpr (w445762 (by omega)))

theorem w221732 {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ w553964 γ) (ho : w875373 γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem w039741 {γ : Γ} (hl : w553964 γ < 0) : γ < 1 := by
  by_contra h
  have h1 := w346675 one_ne_zero (not_lt.mp h)
  have h2 : w553964 (1 : Γ) = 0 := by simp [w553964]; rfl
  linarith

theorem w635645 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {x z : F} (h : S.w579066 z < S.w579066 x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.w579066 (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr hx))]
    exact h
  have hl : w553964 (S.w579066 (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (w221732 (S.w579066.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.w342915 _)))
  rw [← S.size d] at hl
  have h2 := w039741 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem w036875 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simp [w875373]; rfl
  | succ n ih =>
    rw [pow_succ, w713516 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w158276 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m w815056 => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, w815056]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem w406257 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have w513829 : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (v407895 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (v407895 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have w255491 : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold v489398
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' w513829 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (w255491 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (w255491 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem w585776 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := fun x => by
    unfold v407895
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : w403562 D δ (-g) (-h) = w403562 D δ g h + (δ (-h) + δ h) / (2 * h) * v407895 D g -
      (δ (-g) + δ g) / (2 * g) * v407895 D h := by
    unfold w403562 symbol v407895
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem w987262 {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w223271 {t M J : Γ} (w846707 : 0 < t) (w038255 : t < 1) (w513829 : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w513829.ne'))
      (pow_lt_one₀ w846707.le w038255 (by norm_num))

theorem w536050 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : v090508 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < n746359 w v) (h1 : w (v 1) = n746359 w v) (h2 : w (v 2) = n746359 w v)
    (h3 : w (v 3) = n746359 w v) (hep : f670928 D w v < J) (hjk : w648164 D w δ (v ∘ swap 0 2) ≤ J) :
    v885041 w v (v 0 * v674267 D δ q (v ∘ swap 0 2) / v 2 ^ 2 + v407895 D (v 1 / v 3) * w868153 D v / v 2) <
      J ^ 14 := by
  have hN : n746359 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (w573381 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (w573381 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / n746359 w v := ⟨_, rfl⟩
  have w846707 : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have w038255 : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have w632629 : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have w499652 : pp D w v 1 3 = w (v407895 D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have w417024 : pp D w v 2 3 = w (v407895 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have w973938 : pp D w v 0 3 = t * w (v407895 D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have w704676 : pp D w v 0 1 = t * w (v407895 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have w624511 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * n746359 w v * n746359 w v * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have w178071 : w648164 D w δ (v ∘ swap 0 2) = t * w (w403562 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [w648164, w641135, hp]
    simp only [Function.comp_apply, s1, s2, w624511]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine w987262 (w178071 ▸ hjk) (w987262 ?_ (w973938 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' w038255.le) ?_
    exact w499652 ▸ hpp 1 3
  have hga : t * w (w868153 D v) ^ 7 ≤ f670928 D w v := by
    have hle : w (w868153 D v) ≤ max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine w987262 (w704676 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' w038255.le) (w417024 ▸ hpe 2 3)
  have w730512 : w (v407895 D (v 1 / v 3)) ^ 7 ≤ f670928 D w v := w499652 ▸ hpe 1 3
  have w586492 : v 1 / v 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (w573381 0) (w573381 3)
  have hH : w (v674267 D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : v674267 D δ q (v ∘ swap 0 2) = v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [v674267, Function.comp_apply, s1, s2, w624511, neg_div]
    rw [e]
    exact le_trans (w406257 D w δ q hq (neg_ne_zero.mpr w586492) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (w585776 D w δ hA w586492 g1) 2)
  have w986768 : n746359 w v * w (v 0 * v674267 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      v407895 D (v 1 / v 3) * w868153 D v / v 2) ≤ max (t * w (v674267 D δ q (v ∘ swap 0 2)))
      (w (v407895 D (v 1 / v 3)) * w (w868153 D v)) := by
    have hle : w (v 0 * v674267 D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        v407895 D (v 1 / v 3) * w868153 D v / v 2) ≤ max (w (v 0 * v674267 D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (v407895 D (v 1 / v 3) * w868153 D v / v 2)) := w.map_add _ _
    have w986238 : n746359 w v * w (v 0 * v674267 D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (v674267 D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have w779527 : n746359 w v * w (v407895 D (v 1 / v 3) * w868153 D v / v 2) =
        w (v407895 D (v 1 / v 3)) * w (w868153 D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← w986238, ← w779527, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have w851177 : ∀ E, v885041 w v E = (t * (n746359 w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [v885041, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [w851177, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' w986768 7) zero_le) ?_
  rcases le_total (t * w (v674267 D δ q (v ∘ swap 0 2))) (w (v407895 D (v 1 / v 3)) * w (w868153 D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (v407895 D (v 1 / v 3)) * w (w868153 D v)) ^ 7 =
        (t * w (w868153 D v) ^ 7) * w (v407895 D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (v407895 D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (w868153 D v) ^ 7) * w (v407895 D (v 1 / v 3)) ^ 7 ≤ f670928 D w v * f670928 D w v :=
          mul_le_mul' hga w730512
      _ = f670928 D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (w223271 w846707 w038255 w632629 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem w988543 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) (h3 : w (v 3) = n746359 w v) :
    w (∏ i, v i) ^ 2 / n746359 w v * w (v407895 D (v 2 / v 3) * w868153 D v / v 1) ^ 7 ≤ f670928 D w v ^ 2 := by
  have hN : n746359 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (w573381 1)
  have w400025 : w (v 2) ≤ n746359 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / n746359 w v := ⟨_, rfl⟩
  have w038255 : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact w400025
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have w704676 : pp D w v 0 1 = w (v407895 D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have w417024 : pp D w v 2 3 = t * w (v407895 D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (w868153 D v) ^ 7 ≤ f670928 D w v := by
    have hle : w (w868153 D v) ≤ max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine w987262 ?_ (w417024 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' w038255) (w704676 ▸ hpe 0 1)
  have hP : w (∏ i, v i) = n746359 w v * n746359 w v * w (v 2) * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / n746359 w v * w (v407895 D (v 2 / v 3) * w868153 D v / v 1) ^ 7 =
      (t * w (v407895 D (v 2 / v 3)) ^ 7) * (t * w (w868153 D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (w417024 ▸ hpe 2 3) hga

theorem w322626 {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have w351557 : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have w053284 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have w253539 : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at w053284
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, w053284, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, w053284, mul_one]
    exact hc
  · rw [map_mul, w351557, one_mul]
    exact hc'

theorem w590789 : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem w710717 : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem w426647 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ w381277 D S.w579066 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → v885041 S.w579066 (u ∘ σ) E = w492462 D S.w579066 S.δ0 u) ∧
        (σ 0 ∉ I → v885041 S.w579066 (u ∘ σ) E < w492462 D S.w579066 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, w875373 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.w579066 u i j = f670928 D S.w579066 u → ∀ d, 0 ≤ w875373 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.w579066 (u (σ 0)) = n746359 S.w579066 u → S.w579066 (u (σ 1)) = n746359 S.w579066 u →
      S.w579066 (u (σ 3)) = n746359 S.w579066 u →
      S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u) (w513829 : f670928 D S.w579066 u < w114185 D S.w579066 S.δ0 u) : False := by
  have hs : w897359 D u := hS.2.1
  have w573381 : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.w579066 S.δ0 q0 S.small S.w121116 hS.2.2.2.1
  have hq : ∀ x, S.w579066 (q0 x) ≤ S.w579066 x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ i)
  have w595136 : n746359 S.w579066 u ≠ 0 := fun h =>
    (S.w579066.ne_zero_iff.mpr (w573381 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have w632629 : 0 < w114185 D S.w579066 S.δ0 u := lt_of_le_of_lt zero_le w513829
  have w181890 : w492462 D S.w579066 S.δ0 u = w114185 D S.w579066 S.δ0 u ^ 14 := by
    rw [w492462, dite_eq_right hz]
    show max (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) ^ 14 = _
    rw [max_eq_right w513829.le]
  have hjk : ∀ ρ : Perm (Fin 4), w648164 D S.w579066 S.δ0 (u ∘ ρ) ≤ w114185 D S.w579066 S.δ0 u := by
    intro ρ
    have hR : w114185 D S.w579066 S.δ0 u ^ 14 =
        max (f670928 D S.w579066 (u ∘ ρ)) (w114185 D S.w579066 S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← w181890, ← hsy.2.1 ρ, w492462, dite_eq_right fun h => hz (w097546 D S.w579066 u ρ h)]
      rfl
    have hm : max (f670928 D S.w579066 (u ∘ ρ)) (w114185 D S.w579066 S.δ0 (u ∘ ρ)) ≤ w114185 D S.w579066 S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => w648164 D S.w579066 S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have w752278 : ∀ ρ : Perm (Fin 4), ¬ w623087 D S.w579066 (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply w097546 D S.w579066 u ρ
    refine ⟨0, ?_⟩
    have e : w694462 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [w694462]
    rw [e]
    exact h.1
  have w266835 : ∀ ρ : Perm (Fin 4), S.w579066 (u (ρ 0)) = n746359 S.w579066 u →
      w293445 D S.w579066 S.δ0 q0 (u ∘ ρ) (v674267 D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := w752278 (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ w623087 D S.w579066 ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [w641135]
      exact h
  have w247376 : ∀ (ρ : Perm (Fin 4)) E, v885041 S.w579066 (u ∘ ρ) E =
      (S.w579066 (∏ i, u i) ^ 2 * S.w579066 E ^ 7 / S.w579066 (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [v885041, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have w740289 : ∀ k, S.w579066 (u k) < n746359 S.w579066 u → k ∉ I := by
    intro k hk w678527
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.w579066 (u (σ 0)) < n746359 S.w579066 u := by rw [hσ]; exact hk
    have w745764 := (hB σ E hE).1 (by rw [hσ]; exact w678527)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact w752278 σ hn
    · rw [w641135] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.w579066 (u (σ 1)) = n746359 S.w579066 u :=
        w033151 hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [w641135] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := w536050 D S.w579066 S.δ0 q0 S.w121116 hq (u ∘ σ) (fun i => w573381 _)
        (w114185 D S.w579066 S.δ0 u) (by rw [w641135]; exact hk') (by rw [w641135]; exact h1)
        (by rw [w641135]; exact h2) (by rw [w641135]; exact h3) (by rw [w847387]; exact w513829) hj2
      rw [w745764, w181890] at hb
      exact lt_irrefl _ hb
  have w286148 : ∀ σ : Perm (Fin 4), S.w579066 (u (σ 0)) = n746359 S.w579066 u →
      S.w579066 (u (σ 1)) = n746359 S.w579066 u → S.w579066 (u (σ 3)) = n746359 S.w579066 u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, w875373 (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.w579066 (∏ i, u i) ≠ 0 :=
      S.w579066.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => w573381 i)
    have hc0 : 0 < S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) w595136)
    have w931234 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have w686179 := w266835 σ h0
    have w148147 := w266835 (σ * swap 0 1) (by rw [w931234]; exact h1)
    rw [w931234, Perm.coe_mul] at w148147
    obtain ⟨w912665, w928381⟩ : ∃ w912665, w912665 = v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨w725258, w822613⟩ : ∃ w725258, w725258 = v674267 D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← w928381] at w686179
    rw [← w822613] at w148147
    have hQ : ∀ ρ : Perm (Fin 4), S.w579066 (u (ρ 0)) = n746359 S.w579066 u → ∀ E, v885041 S.w579066 (u ∘ ρ) E =
        (S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u * S.w579066 E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [w247376, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have w417174 : v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1) =
        w912665 + u (σ 0) / u (σ 1) * w725258 - v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1) := by
      rw [w928381, w822613]
      ring
    rw [w417174, map_div₀, map_mul, map_pow, map_pow, h0, w181890,
      mul_div_right_comm (S.w579066 (∏ i, u i) ^ 2)] at hKs
    have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
    have hX : S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u *
        S.w579066 (w912665 + u (σ 0) / u (σ 1) * w725258 - v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) /
          u (σ 1)) ^ 7 < w114185 D S.w579066 S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w632629.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u *
        S.w579066 (v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) ^ 7 <
        w114185 D S.w579066 S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := w988543 D S.w579066 (u ∘ σ) (fun i => w573381 _) (by rw [w641135]; exact h0)
        (by rw [w641135]; exact h1) (by rw [w641135]; exact h3)
      rw [hp, w641135, w847387] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ w513829 zero_le (by norm_num))
    have hsum : S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u * S.w579066 (w912665 + u (σ 0) / u (σ 1) * w725258) ^ 7 <
        w114185 D S.w579066 S.δ0 u ^ 2 := by
      have e : w912665 + u (σ 0) / u (σ 1) * w725258 =
          (w912665 + u (σ 0) / u (σ 1) * w725258 - v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) +
            v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.w579066.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.w579066 (w912665 + u (σ 0) / u (σ 1) * w725258 -
        v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)))
        (S.w579066 (v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ w912665 w686179).1 hI0
    rw [hQ σ h0, w181890, show w114185 D S.w579066 S.δ0 u ^ 14 = (w114185 D S.w579066 S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.w579066 (∏ i, u i) ^ 2 / n746359 S.w579066 u * S.w579066 w912665 ^ 7 = w114185 D S.w579066 S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have w429308 : S.w579066 w912665 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ w632629.ne') hQa.symm
    have hlt : S.w579066 (w912665 + u (σ 0) / u (σ 1) * w725258) < S.w579066 w912665 := by
      by_contra w112245
      refine (lt_irrefl (w114185 D S.w579066 S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp w112245) 7) zero_le
    have hr : S.w579066 (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self w595136]
    have w671507 : S.w579066 (u (σ 0) / u (σ 1) * w725258) = S.w579066 w912665 := by
      have e : u (σ 0) / u (σ 1) * w725258 = (w912665 + u (σ 0) / u (σ 1) * w725258) - w912665 := by ring
      rw [e, S.w579066.map_sub_eq_of_lt_right hlt]
    have w771920 : S.w579066 w725258 = S.w579066 w912665 := by
      rw [← w671507, map_mul, hr, one_mul]
    have w577920 : σ 1 ∈ I := by
      by_contra hb
      have w800715 := (hB (σ * swap 0 1) w725258 (by rw [Perm.coe_mul]; exact w148147)).2
        (by rw [w931234]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [w931234]; exact h1), w771920, hQa, w181890,
        show w114185 D S.w579066 S.δ0 u ^ 14 = (w114185 D S.w579066 S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at w800715
      exact lt_irrefl _ w800715
    refine ⟨w577920, fun d => ?_⟩
    have w459547 := (hR σ w912665 w686179 hI0).1 d
    have w994911 := (hR (σ * swap 0 1) w725258 (by rw [Perm.coe_mul]; exact w148147)
      (by rw [w931234]; exact w577920)).1 d
    rw [w931234] at w994911
    have hu0 := w573381 (σ 0)
    have hu1 := w573381 (σ 1)
    have w773064 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => w573381 i
    have w503550 : w912665 ≠ 0 := fun h => w429308 (by rw [h, map_zero])
    have w510159 : w725258 ≠ 0 := fun h => w429308 (by rw [← w771920, h, map_zero])
    have w337609 : (∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (w912665 ^ 7 + (u (σ 0) / u (σ 1) * w725258) ^ 7) / u (σ 0) := by
      field_simp
    have w333658 : S.w579066 ((∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1))) <
        S.w579066 ((∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0)) := by
      rw [w337609, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.w579066 (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (w158276 S.w579066 _ _ w671507) ?_
      rw [pow_succ' (S.w579066 w912665) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ w429308))
    have w775185 := w635645 S w333658 d
    have w424745 : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * w912665 ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right w775185]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have w055743 : S.w d ((∏ i, u i) ^ 2 * w725258 ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ w773064) (pow_ne_zero _ w510159)) hu1)
    have ho := congrArg w875373 w424745
    rw [map_mul, w713516 (by rw [map_pow]; exact pow_ne_zero _ hr0) w055743, w994911, w459547,
      map_pow, w036875 hr0] at ho
    omega
  obtain ⟨k, w678527⟩ := hI
  have w844260 : S.w579066 (u k) = n746359 S.w579066 u := by
    by_contra h
    exact w740289 k (lt_of_le_of_ne (hle k) h) w678527
  have w313712 : ∀ a, S.w579066 (u a) = n746359 S.w579066 u → ∃ c : K,
      S.w579066 (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (w573381 a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := w590789 k a hka
    obtain ⟨c', w329562, w425945, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.w579066 (u c') = n746359 S.w579066 u := by
      by_cases hx : S.w579066 (u x) = n746359 S.w579066 u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, w033151 hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, w694113⟩ := w710717 k a c' hka (Ne.symm w329562) (Ne.symm w425945)
    have hp := w286148 σ (by rw [e0]; exact w844260) (by rw [e1]; exact ha) (by rw [w694113]; exact hc')
      (by rw [e0]; exact w678527)
    rw [e0, e1] at hp
    have w399561 : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      w337596 ((S.w d).ne_zero_iff.mpr (div_ne_zero (w573381 k) (w573381 a)))
        (by rw [S.size, map_div₀, w844260, ha, div_self w595136]; exact w042134 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ w399561
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.w579066 (u j) = n746359 S.w579066 u
  · obtain ⟨ci, hci⟩ := w313712 i hi
    obtain ⟨w391106, hcj⟩ := w313712 j hj
    apply hc (ci / w391106)
    have hx : S.w579066 (u k / u j) = 1 := by rw [map_div₀, w844260, hj, div_self w595136]
    have hy : S.w579066 (u k / u i) = 1 := by rw [map_div₀, w844260, hi, div_self w595136]
    have := w322626 S.w579066 hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := w573381 i
      have := w573381 j
      have := w573381 k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (w573381 i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem w979315 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ w381277 D S.w579066 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → v885041 S.w579066 (u ∘ σ) E = w492462 D S.w579066 S.δ0 u) ∧
        (σ 0 ∉ I → v885041 S.w579066 (u ∘ σ) E < w492462 D S.w579066 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, w875373 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.w579066 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.w579066 u i j = f670928 D S.w579066 u → ∀ d, 0 ≤ w875373 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.w579066 (u (σ 0)) = n746359 S.w579066 u → S.w579066 (u (σ 1)) = n746359 S.w579066 u →
      S.w579066 (u (σ 3)) = n746359 S.w579066 u →
      S.w579066 ((∏ i, u i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * v674267 D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        v407895 D (u (σ 2) / u (σ 3)) * w868153 D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u) (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) : False := by
  have hM : w357267 u S q0 I := ⟨hz, hB, hR, hP, hK, w513829⟩
  obtain ⟨C⟩ := w936297 hS hM
  have hsq := w189238 hS hM C
  by_cases hg : S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u ∨ w868153 D u = 0
  · exact w009270 hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * w868153 D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.w579066 (w868153 D u) ^ 28 * S.w579066 (∏ i, u i) ^ 4 < w479638 D S.w579066 u := hg.1
  obtain ⟨d, hd⟩ := w310059 hS hx 4 (by norm_num)
  have hd' : 4 * w875373 (n746359 (S.w d) u) < w875373 (S.w d ((∏ i, u i) * w868153 D u ^ 7)) := by
    exact_mod_cast hd
  exact w380350 hS hM C hg' hsq d hd' (w721598 hS hM C hg' hsq d hd')


theorem w185999 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : w192698 u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ w381277 D S.w579066 u) : False := by
  have hB := fun σ E hE => w791022 hS σ E hE
  have hR := fun σ E hE hk => w395276 hS σ E hE hk
  have hP := fun i j h d => w696831 hS i j h d
  have hK := fun σ h0 h1 h3 => w810703 hS hz σ h0 h1 h3
  rcases lt_or_ge (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) with w513829 | w513829
  · exact w426647 hS hI hz hB hR hP hK w513829
  · exact w979315 hS hI hz hB hR hP hK w513829

theorem w536726 (hL : Loc) : w208514 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hT hM hE i hi
  have hS : w192698 u S q0 q I := ⟨hL, hs, hb, w029106, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), o153732 D S.w579066 (u ∘ ρ) < f670928 D S.w579066 u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := w419490 (w376705 hS ρ) (by rwa [w847387]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have w007372 : o153732 D S.w579066 (u ∘ τ) < f670928 D S.w579066 u := hi
  have w922698 : o153732 D S.w579066 (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < f670928 D S.w579066 u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, w748902]
    exact w007372
  have hz2 : o153732 D S.w579066 (u ∘ ⇑(τ * w658122)) < f670928 D S.w579066 u := by
    have e : u ∘ ⇑(τ * w658122) = (u ∘ τ) ∘ w658122 := rfl
    rw [e, w126806]
    exact w007372
  have hz3 : o153732 D S.w579066 (u ∘ ⇑(τ * w658122 * swap (0 : Fin 4) 1)) < f670928 D S.w579066 u := by
    have e : u ∘ ⇑(τ * w658122 * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * w658122)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, w748902]
    exact hz2
  have a := key τ w007372
  have b := key _ w922698
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : w658122 0 = 2 := by decide
  have p1 : w658122 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem w375101 (hL : Loc) : w139049 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb w029106 hf I hI hT hM hE
  by_contra hz
  exact w185999 ⟨hL, hs, hb, w029106, hf, hT, hM, hE⟩ hI hz

end w335994

theorem w335994 : w927513 := by
  intro hL
  exact w335994.w708520 (w335994.w375101 hL) (w335994.w536726 hL)

end w439130.w559789
