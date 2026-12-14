module

public import P.M05742
public import P.M44948
public import P.M80661
public import P.M62868
public import P.M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w445215
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w357961.w075803.w745122 W n} {ξ : w672285 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def v945348 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def v778588 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem w183533 (a : ι × Fin n → ℝ≥0) : v945348 a + v778588 a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [v945348, v778588, wt]

def w637788 (w : Matrix ι ι (v608917 p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (v608917 p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem w442050 {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det) (s : Finset ι) : w012146 (w637788 w s) :=
  w920300.w296662.w565755.v249888.w413537.w008069
    (by rw [w637788, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem w875878 (w : Matrix ι ι (v608917 p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    w637788 w (insert α s) = (w637788 w s).updateRow (Sum.inl α)
      (w637788 w s (Sum.inl α) + ((p : v608917 p) ^ 0 * 1) • w637788 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [w637788, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem w298052 (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → w131897 → ZMod (p ^ n)) (w512847 : w369767 fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (w637788 w s) (wt a) = ξ Z (w637788 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [w875878 w hα, hξ.w381272 Z (w637788 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr w512847
      (w442050 hw s₀) (fun k => le_of_eq rfl), ih]

theorem v427434 (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (v608917 p)} (hM : w012146 M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → v608917 p))
    (Z : ι ⊕ ι → w131897 → ZMod (p ^ n)) (w512847 : w369767 fun ω α => Z α ω) (Y : ι → w131897 → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (w388665 : w369767 fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (w055743 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : w012146 w := w920300.w296662.w565755.v249888.w413537.w008069 hw
  have w189426 : w369767 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact w388665
  have w275348 := hξ.pull Z L w a w512847 w189426 hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at w275348
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b w512847 hM w055743, hML, hb, w275348]

theorem w903995 (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : w131897 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : w131897 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' w004449
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → w131897 → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with w508491
  have w512847 : w369767 fun ω α => Z α ω := by
    have h := w063112.w523873 w004449 (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : w369767 fun ω α => E ω α := w063112.w812984 w004449
  have w745764 : w369767 fun ω α => E' ω α := w063112.w949131 w004449
  have hS : w369767 fun ω α => E ω α + E' ω α := by
    have h := w369767.comp w004449 (w904530 (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have w308160 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → v945348 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → v778588 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (w637788 w Finset.univ) (v945348 a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    v427434 hξ hw (w442050 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [w637788, Matrix.mul_apply, Matrix.one_apply])
      Z w512847 _ (fun α ω => by simp [Fintype.sum_sum_type, w508491, Matrix.one_apply]) hS (v945348 a) a w308160 fun q => rfl
  have h2 : ξ Z (w637788 w Finset.univ) (v778588 a) = ξ (fun α ω => E' ω α) w a :=
    v427434 hξ hw (w442050 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [w637788, Matrix.mul_apply, Matrix.one_apply])
      Z w512847 _ (fun α ω => by simp [Fintype.sum_sum_type, w508491, Matrix.one_apply]) w745764 (v778588 a) a hr0 fun q => rfl
  have h3 : ξ Z (w637788 w ∅) (v945348 a) = ξ (fun α ω => E ω α) w a :=
    v427434 hξ hw (w442050 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [w637788, Matrix.mul_apply, Matrix.one_apply])
      Z w512847 _ (fun α ω => by simp [Fintype.sum_sum_type, w508491, Matrix.one_apply]) hE (v945348 a) a w308160 fun q => rfl
  have h4 : ξ Z (w637788 w ∅) (v778588 a) = ξ (fun α ω => E' ω α) w a :=
    v427434 hξ hw (w442050 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [w637788, Matrix.mul_apply, Matrix.one_apply])
      Z w512847 _ (fun α ω => by simp [Fintype.sum_sum_type, w508491, Matrix.one_apply]) w745764 (v778588 a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (w637788 w Finset.univ) (v945348 a) ⊞₂ ξ Z (w637788 w Finset.univ) (v778588 a) := by rw [h1, h2]
    _ = ξ Z (w637788 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ w512847 (w442050 hw _), w183533]
    _ = ξ Z (w637788 w ∅) (wt a) := w298052 hξ hw Z w512847 a _
    _ = ξ Z (w637788 w ∅) (v945348 a) ⊞₂ ξ Z (w637788 w ∅) (v778588 a) := by
      rw [← w183533, hξ.add Z _ _ _ w512847 (w442050 hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem w983432 (hξ : w970193 ζ ξ κ) {w : Matrix ι ι (v608917 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : w131897 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.w163620 (fun α ω => E ω α) w a g hE
    (w920300.w296662.w565755.v249888.w413537.w008069 hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w784688 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (x : v608917 p) :
    w762319 (fun E : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (w846005 r x) (v133105 (m + 1) c)) ∧
      Le (fun E : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (w846005 r x) (v133105 (m + 1) c))
        (fun E : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (w846005 r x) (v133105 (m + 1) c)) := by
  have hw : IsUnit (w846005 (R := v608917 p) r x).det := by rw [w507908]; exact isUnit_one
  exact ⟨⟨w983432 hξ.2 hw _, fun E hE => w928486.w419085 hξ.2 hw _ hE⟩, w903995 hξ.2 hw _⟩

end w920300.w047857.w445215
