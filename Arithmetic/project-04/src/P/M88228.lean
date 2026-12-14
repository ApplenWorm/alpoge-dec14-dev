module

public import P.M25422
public import P.M24769
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : v747052.{u} R}

theorem w362738 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (w051120 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => w004256.2 (v998217.1 hx j))
    (w730841 _ _ (w020551 R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (w051120 R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [w972527] using w458927 (w051120 R fun _ : Unit => j).transpose U

theorem w416296 [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.w530411 B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← w182493, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.v117787]

theorem w031894 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') U = v814383 v (fun i => U (.inl i)) ⊔ v814383 v' fun i => U (.inr i) := by
  classical
  simp only [v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w898605 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (v814383 v fun i => U i ⊔ V i) = v814383 v U ⊔ v814383 v V := by
  simp only [v814383, v345744, Sub.v732127]
  exact Finset.sup_sup

theorem w084317 (v : ι → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ι := by
  have h := w458927 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [w972527] at h

omit [Fintype ι] in
theorem w524835 [DecidableEq ι] {v : Matrix ι κ R} : w446596 v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem w611291 [DecidableEq ι] (t : Matrix ι κ R) : w446596 (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  w524835.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : w738040.{u} R}

theorem w306537 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.w668624 _ _ _)

theorem w377411 (A B : N.L ι) : (N.rel A.1 B.1).toReal = w919496.rel A B := by
  let O : N.L ι := ⟨_, N.w217317 ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.w961613 C.1, ← N.w961613 A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.w961613 O.1 C.1, ← N.w961613 O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (w306537 _ _) (w306537 _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (w306537 _ _) (w306537 _ _)] at h₁'
  rw [← N.w961613]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem w977988 (A B : N.L ι) : ENNReal.ofReal (w919496.v560712 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [w919496.w189959, ← w377411, ← w377411, ← ENNReal.toReal_add (w306537 _ _) (w306537 _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨w306537 _ _, w306537 _ _⟩)]

theorem w645728 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := w919496.w645728 a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (w977988 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [w977988, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem w078645 {a : ℕ → N.tov747052.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (w306537 ⟨_, ha 0⟩ c) (iSup_le fun n => N.w895721 _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem w535229 (A : N.L ι) : N.shift 0 ι A = A := w529494.w535229 A

def w621802 (N : w738040.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.w217317 ι⟩

@[simp] theorem w574602 (φ : ℝ) : (w621802 N φ ι).1 = N.w206993 φ ι := rfl

theorem w685977 (φ : ℝ) : N.w206993 φ ι ∈ N.L ι := (w621802 N φ ι).2

theorem w421998 : N.w206993 0 ι = N.o.pow ι := by rw [w738040.w206993, neg_zero, w535229]

theorem w439669 (s φ : ℝ) : N.shift s ι (w621802 N φ ι) = w621802 N (φ - s) ι := by
  rw [w621802, w621802, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem w135178 : Antitone fun φ => N.w206993 φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.w217317 ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.w217317 ι⟩ from
    (N.w415033 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem w627918 (t : Matrix κ ι R) (φ : ℝ) : (N.w206993 φ ι).map t ≤ N.w206993 φ κ := by
  have h := N.w939556 (-φ) t ⟨_, N.w217317 ι⟩ ⟨_, N.w217317 κ⟩
  simp only [sup_eq_right.2 (w458927 t N.o)] at h
  exact le_sup_left.trans h.ge

theorem w075624 (φ : ℝ) : (N.w206993 φ Unit).pow ι = N.w206993 φ ι := by
  refine le_antisymm ?_ fun x hx => v998217.2 fun j => ?_
  · rw [w362738]
    exact Finset.sup_le fun j _ => w627918 _ φ
  · exact w004256.1 (w122697.1 (w627918 (w051120 R fun _ : Unit => j) φ) hx)

theorem w263490 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ w621802 N φ ι)).1 = (N.shift s ι A).1 ⊔ N.w206993 (φ - s) ι := by
  rw [OrderIso.map_sup, w439669]
  rfl

end w357961.w145762
