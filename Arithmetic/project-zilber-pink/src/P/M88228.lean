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
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [w972527] using w458927 (w051120 R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.v663963 (w051120 R fun _ : Unit => j) :=
    fun x hx => w942522.2 fun j _ => w004256.2 (v998217.1 hx j)
  exact h.trans (w730841 _ _ (w020551 R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (w051120 R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem w416296 [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.w530411 B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← w182493, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.v117787]

theorem w031894 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') U = v814383 v (fun i => U (.inl i)) ⊔ v814383 v' fun i => U (.inr i) := by
  delta Sub.v814383
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w898605 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (v814383 v fun i => U i ⊔ V i) = v814383 v U ⊔ v814383 v V := by
  delta Sub.v814383
  simp only [v345744, Sub.v732127]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem w084317 (v : ι → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ι := by
  have h := w458927 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [w972527] at h

omit [Fintype ι] in
theorem w524835 [DecidableEq ι] {v : Matrix ι κ R} : w446596 v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem w611291 [DecidableEq ι] (t : Matrix ι κ R) : w446596 (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  w524835.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : w738040.{u} R}

theorem w306537 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := w738040.w306537 A B

private theorem w771069 (A B : N.L ι) : 0 ≤ w919496.rel A B :=
  sub_nonneg.2 (w919496.strict.monotone inf_le_left)

theorem w377411 (A B : N.L ι) : (N.rel A.1 B.1).toReal = w919496.rel A B := by
  rw [w738040.w903916, ENNReal.toReal_ofReal (w771069 A B)]

theorem w977988 (A B : N.L ι) : ENNReal.ofReal (w919496.v560712 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [w738040.w903916, w738040.w903916, ← ENNReal.ofReal_add (w771069 A B) (w771069 B A)]
  congr 1
  have := w919496.w391512 A B
  simp only [w919496.v560712, w919496.rel, inf_comm B A]
  linarith

theorem w645728 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.w645728 (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem w078645 {a : ℕ → N.tov747052.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (w738040.w306537 ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.w895721 _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem w535229 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def w621802 (N : w738040.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.w217317 ι⟩

@[simp] theorem w574602 (φ : ℝ) : (w621802 N φ ι).1 = N.w206993 φ ι := rfl

theorem w685977 (φ : ℝ) : N.w206993 φ ι ∈ N.L ι := (w621802 N φ ι).2

theorem w421998 : N.w206993 0 ι = N.o.pow ι := by
  delta w738040.w206993
  rw [neg_zero, w535229]

theorem w439669 (s φ : ℝ) : N.shift s ι (w621802 N φ ι) = w621802 N (φ - s) ι := by
  rw [w621802, w621802, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem w135178 : Antitone fun φ => N.w206993 φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.w217317 ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.w217317 ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.w217317 ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.w217317 ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.w415033 _ ι (sub_nonneg.2 h)).1

theorem w627918 (t : Matrix κ ι R) (φ : ℝ) : (N.w206993 φ ι).map t ≤ N.w206993 φ κ := by
  have h := N.w939556 (-φ) t ⟨_, N.w217317 ι⟩ ⟨_, N.w217317 κ⟩
  simp only [sup_eq_right.2 (w458927 t N.o)] at h
  delta w738040.w206993
  rw [h]
  exact le_sup_left

theorem w075624 (φ : ℝ) : (N.w206993 φ Unit).pow ι = N.w206993 φ ι := by
  refine le_antisymm ?_ fun x hx => v998217.2 fun j => ?_
  · rw [w362738]
    exact Finset.sup_le fun j _ => w627918 _ φ
  · have := w627918 (w051120 R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [w120907] at this

theorem w263490 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ w621802 N φ ι)).1 = (N.shift s ι A).1 ⊔ N.w206993 (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, w439669, w574602]

end w357961.w145762
