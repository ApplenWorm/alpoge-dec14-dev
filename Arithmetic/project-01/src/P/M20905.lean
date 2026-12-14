module

public import P.M65924
public import P.M10269
public import P.M58584
public import P.M21322
public import P.M19577

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w248760
open v747052 v747052.Sub

section lattice
variable (M : w924590.{0} ℚ) {σ : Type} [Fintype σ] (K : M.tov747052.Sub σ)

def w928336 (X : M.tov747052.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.tov747052.Sub σ}

theorem w071841 (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : w928336 M K X ≤ w928336 M K Y :=
  ENNReal.toReal_mono hY (M.w473026 h K)

theorem w248743 (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    w928336 M K (X ⊓ Y) = w928336 M K X + w928336 M K Y - w928336 M K (X ⊔ Y) := by
  have fin {Z : M.tov747052.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.w473026 h K)
  have h := congrArg ENNReal.toReal (M.w680505 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [w928336]
  linarith

theorem w102340 {a b c d : M.tov747052.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    w928336 M K (a ⊓ c) + w928336 M K (b ⊓ d) - w928336 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ w928336 M K (a ⊓ d) := by
  have fin {Z : M.tov747052.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.w473026 (h.trans le_sup_left) K)
  have w391512 := w248743 (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : w928336 M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ w928336 M K (a ⊓ d) :=
    w071841 (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : w928336 M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ w928336 M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    w071841 (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section w270753
variable {M : v747052.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem w350990 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : v345744 (fun m => q m i) (U i) ≤ w270753 q U :=
  le_sup (f := fun i => v345744 (fun m => q m i) (U i)) (mem_univ i)

theorem w084317 (v : σ → ℚ) (U : M.Sub Unit) : v345744 v U ≤ pow σ U := by
  simpa only [w972527, v345744] using w458927 (Matrix.of fun i (_ : Unit) => v i) U

theorem w982551 [DecidableEq σ] (K : M.Sub Unit) : w581994 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [v795506, w581994]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [w996693, Matrix.one_apply, eq_comm]

theorem w889764 [DecidableEq σ] (U : M.Sub Unit) : w270753 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (w303464.w889764 _).trans (w982551 U)
end w270753

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : w141786 C R} (ρ : w256928 r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def v814383 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := w270753 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem w982685 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ v814383 ρ k a v := le_sup_right

theorem w603152 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : v345744 (fun m => v m i) (ρ.U (a i)) ≤ v814383 ρ k a v :=
  (w350990 v (ρ.U ∘ a) i).trans le_sup_left

theorem v011502 {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, v345744 (fun m => v m i) (ρ.U (a i)) ≤ T) : v814383 ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem w770267 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (v814383 ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [v814383, ρ.M.w899563, ← w982551]
  exact h

theorem w127764 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (v814383 ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [w770267]
  exact ENNReal.coe_ne_top

theorem w832545 (a : ι → C) (v : Matrix σ ι ℚ) :
    w928336 ρ.M.tow924590 (pow σ (ρ.K k)) (v814383 ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (w770267 ρ k a v)

theorem w031894 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    v814383 ρ k (Sum.elim a a') (Matrix.fromCols v v') = v814383 ρ k a v ⊔ v814383 ρ k a' v' := by
  rw [v814383, Sum.comp_elim, w303464.w745588, sup_sup_distrib_right]
  rfl

theorem w503060 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    w928336 ρ.M.tow924590 (pow σ (ρ.K k)) (v814383 ρ k a v ⊓ v814383 ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := w127764 ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [w031894] at hT
  rw [w248743 hT (w982685 ..) (w982685 ..) le_sup_left le_sup_right, ← w031894, w832545, w832545,
    w832545]

theorem w698447 [DecidableEq σ] (c : C) : v814383 ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [w890520, ← w889764 (ρ.U c)]
  rfl
end span

theorem w907745 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.v122109 k c := by
  obtain ⟨ρ⟩ := r.w273739
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← w832545 ρ, w698447, w928336, ρ.M.w961527, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [w141786.v122109, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section w190780
variable {C C' R : Type} {r : w879198 (C × C') R} (ρ : w256928 r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def w190780 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  v814383 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem w314048 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ w190780 ρ k a v a' v' := le_sup_right

theorem w172909 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    v345744 (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ w190780 ρ k a v a' v' :=
  w603152 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem w126415 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    w190780 ρ k a v a' v' ⊔ w190780 ρ k b w a' v' = w190780 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (v011502 ρ k (w982685 ..) fun i => ?_) (v011502 ρ k (w982685 ..) fun i => ?_))
    (v011502 ρ k (le_sup_of_le_left (w982685 ..)) ?_)
  · exact w172909 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact w172909 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (w172909 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (w172909 ρ k b w a' v' i j)

theorem w220936 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    w190780 ρ k a v a' v' ⊔ w190780 ρ k a v b' w' = w190780 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (v011502 ρ k (w982685 ..) fun i => ?_) (v011502 ρ k (w982685 ..) fun i => ?_))
    (v011502 ρ k (le_sup_of_le_left (w982685 ..)) ?_)
  · exact w172909 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact w172909 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (w172909 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (w172909 ρ k a v b' w' i j)
end w190780

theorem w607759 {C R : Type} (r : w879198 C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.w170130 c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.w273739
  have high : v814383 ρ k (fun i => ⟨a i, 0⟩) v ≤ v814383 ρ k (fun i => ⟨a i, c⟩) v :=
    v011502 ρ k (w982685 ..) fun i =>
      (w766337 _ (ρ.w994005 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (w603152 ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : v814383 ρ k (fun i => ⟨a i, 0⟩) v ≤ v814383 ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine v011502 ρ k (w982685 ..) fun i => (w084317 ..).trans ?_
    rw [w698447]
    simpa [w256928.low] using w671133 (ι := σ) (ρ.w115402 (hc (a i)) 0 fun _ : Unit => k)
  have meet := w071841 (le_inf high plain)
    (ne_top_of_le_ne_top (w127764 ρ k _ v) (ρ.M.w473026 inf_le_left _))
  rw [w503060, w832545] at meet
  linarith

end w357961.v174784.w248760
