import P.M50401

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w471180

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}

def w474752 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem w733438 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : w474752 j (t • c) =
    t • w474752 j c := by
  funext q
  simp only [w474752, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w282892 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (w474752 j c x : ℝ) * w075803.v376252 ρ n κ x y * w474752 j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [w474752, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [w075803.v376252, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [w474752, h]) (by simp)]
  simp [w474752, w075803.v376252]
  ring

omit [Fact p.Prime] in
theorem w933160 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n))
    (hU : w369767 fun ω α => Sum.elim Z V α ω) : w369767 fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (w080701.w904530 f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem w025927 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (v608917 p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : v608917 p) (hw : w012146 w) : w012146 (w.updateRow α (w α + s • w γ)) := by
  rw [w012146, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w492769 (hξ : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hU : w369767 fun ω α => Z α ω)
    (hw : w012146 w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem w940572 (hξ : w970193 ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hU : w369767 fun ω α => Z α ω)
    (hw : w012146 w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    w080701.w381257 s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (w492769 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [w080701.w381257, key, Finset.sum_map_toList]

theorem w797753 (hξ : w970193 ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → w131897 → ZMod (p ^ n)) (M : Matrix ρ A (v608917 p)) (hU : w369767 fun ω α => Z α ω)
    (hM : w012146 M) (j : Fin n)
    (r : ρ) {v : A → v608917 p} (w573381 : M r = v) :
    ξ Z M (w474752 j (Pi.single r 1)) = ξ Z (w304585 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst w573381
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show w474752 j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [w474752, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [w474752, this]

theorem w619153 (hξ : w970193 ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
    (a : σ × Fin n → ℝ≥0) (hU : w369767 fun ω α => Sum.elim Z V α ω) (hw : w012146 w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact w933160 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem w806940 (hξ : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → v608917 p)
    (hU : w369767 fun ω α => Z α ω) (hw : w012146 w)
    (w378092 : ∀ γ m, w499190 (fun j => a (α, j)) m ≤ w499190 (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    w012146 (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have w713276 : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : v608917 p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne w713276.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.w381272 Z _ a α γ 0 (χ γ) w713276 hU hf fun m => by simpa using w378092 γ m).trans he⟩
    simpa using w025927 w713276 (χ γ) hf

def w997791 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → v608917 p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def v117186 {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → w702044 p)
    (i : N) (l : L) : A ⊕ N × L → v608917 p :=
  Sum.elim (Pi.single (k l) ((p : v608917 p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → w702044 p)

def w659863 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (v608917 p) :=
  Matrix.of fun r => r.elim (Sum.elim (w109639 k c t) 0) fun q =>
    if q.2 = Fin.last L then w997791 q.1 else v117186 k c t q.1 q.2

def v918387 {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem w239592 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (v918387 (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [v918387, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [v918387, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [v918387, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def w030831 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (v608917 p) :=
  Matrix.of fun r => r.elim (w997791 i) fun l => if l =
      Fin.last L then Sum.elim (w109639 k c t) 0 else v117186 k c t i l

def w215530 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (v608917 p) :=
  Matrix.of fun r => r.elim (w997791 i) (v117186 k c t i)

def w762472 (r : Option (Fin (L + 1))) : v608917 p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem w195846 {N : ℕ} (i : Fin (N + 1)) : w030831 k c t i =
    (w659863 k c t N).submatrix (v918387 i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [w030831, w659863, v918387]
  · by_cases hl : l = Fin.last L <;> simp [w030831, w659863, v918387, hl]

omit [NeZero p] in
theorem w953445 {N : ℕ} (i : Fin (N + 1)) : w215530 k c t i =
    (w030831 k c t i).updateRow (some (Fin.last L))
    (w030831 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (w762472 γ : v608917 p) • w030831 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [w762472])]
  have w713276 : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [w215530, w030831, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [w215530, w030831, w762472, v117186, w997791, w109639, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [w215530, w030831, w762472, v117186, w997791, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [w713276]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [w215530, w030831, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem w067274 (N : ℕ) (hw : w012146 (w304585 (w109639 k c t))) :
    w012146 (w659863 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold w012146
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (w659863 k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have w181343 : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [w659863, w997791] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [w659863]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [w659863, w997791, Ne.symm hi]
        · simp [w659863, v117186, hl]
  have w681908 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [w659863, v117186, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [w659863]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [w181343]
          · simp [w659863, w997791, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [w659863, v117186, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact w181343 i
    | cast m => exact w681908 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, w659863, w304585, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def w707019 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def w224715 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem w612003 (N : ℕ) (j : Fin n) :
    ∑ i, w474752 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • w707019 (L := L) N i) = w474752 j (w224715 N) := by
  funext ⟨r, j'⟩
  simp only [w474752, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, w707019, w224715]
    · simp [h, w707019, w224715]
  · simp [h]

variable {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w966644 (hξ : w970193 ζ ξ κ) [Fintype A] (Z : A → w131897 → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → w131897 → ZMod (p ^ n)) (j : Fin n)
    (hU : w369767 fun ω α => Sum.elim Z V α ω)
    (hw : w012146 (w304585 (w109639 k c t))) (i : Fin (N + 1)) :
    w950122 ξ Z V k c t j i = ξ (Sum.elim Z V) (w659863 k c t N) (w474752 j (w707019 N i)) := by
  have hB := w067274 k c t N hw
  have hF : w012146 (w030831 k c t i) := by
    rw [w195846]
    exact hB.comp _ (w239592 i)
  obtain ⟨hG, w415612⟩ := w806940 hξ (Sum.elim Z V) (w030831 k c t i) (w474752 j 1)
      (some (Fin.last L)) w762472
    hU hF (fun _ _ => by simp [w474752]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← w953445] at hG w415612
  have w908846 : (fun l => ξ (Sum.elim Z V) (w304585 (v117186 k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (w215530 k c t i) (w474752 j (Pi.single (some l) 1)) :=
    funext fun l => (w797753 hξ _ _ hU hG j (some l) (v := v117186 k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (w304585 (w997791 i)) (Pi.single ((), j) 1) ⊞₂
    w080701.w381257 Finset.univ (fun l =>
        ξ (Sum.elim Z V) (w304585 (v117186 k c t i l)) (Pi.single ((), j) 1)) = _
  rw [w908846, ← w797753 hξ _ _ hU hG j none (v := w997791 i) rfl, w940572 hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : w474752 j (Pi.single none 1) + ∑ l, w474752 j (Pi.single (some l) 1) =
      w474752 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [w474752, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, w415612, hξ.sub _ (w659863 k c t N) ⟨v918387 i, w239592 i⟩ _ hU hB ?_]
  · congr 1
    · exact w195846 k c t i
    funext ⟨r, j'⟩
    show w474752 j 1 (r, j') = w474752 j (w707019 N i) (v918387 i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [w474752, w707019, v918387, h]
      · by_cases hl : l = Fin.last L <;> simp [w474752, w707019, v918387, h, hl]
    · simp [w474752, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [v918387]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [v918387, hl]⟩ hr
        · exact absurd ⟨some l, by simp [v918387, hl]⟩ hr
      · simp [w474752, w707019, hi]

end Frames

end w471180

open w471180 in
theorem w481762 : w471180 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [w304585, w109639]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := w067274 k c t N hw
  have w990265 : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • w950122 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (w659863 k c t N) (w474752 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • w707019 N i)) :=
    funext fun i => by rw [w966644 k c t hξ Z V j hU hw i, w733438, hξ.smul _ _ _ _ hU hB]
  rw [w990265, w940572 hξ _ _ hU hB, w612003,
    (w619153 hξ Z V _ _ hU hw).trans (w797753 hξ _ _ hU hB j none
        (v := Sum.elim (w109639 k c t) 0) rfl).symm,
    v758105, ← w206583, ← w206583, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    w282892, w282892, w282892]
  apply le_of_eq
  simp [Fintype.sum_option, w224715, Pi.single_apply]
  field_simp
  ring

end w439130.w906888.w565755
