import P.M34315

set_option autoImplicit false
noncomputable section
namespace w399838.w930260.w226393
open w581521
variable {R : ℕ}
theorem w661016 {q : ℚ} (h : (w943200 q).p R) : w123946 R (q : ℝ) := (w718058 h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem v276258 {D : w063846} (h : (w943200 D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(w428210.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (w428210.1 h).2.1.2 i j k⟩
theorem w172116 {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : v071449 R P) (l : R ≤ R') : v071449 R' P := ⟨h.1.trans l, (w920358 P.coeff).mono h.2 l⟩
theorem w950578 [Sc] {ι : Type} [Fintype ι] (S : w632472) (k : ℕ) (f : ι → ℕ) (h : ∀ x, w588642 S (w943200 (f x)) k) : w213904 S k w943200 fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end w399838.w930260.w226393
