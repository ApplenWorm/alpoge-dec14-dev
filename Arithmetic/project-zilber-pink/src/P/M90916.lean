import P.M25418
import P.M09462
import P.M72662
import P.M39409
import P.M06449
import P.M41969
import P.M36280

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.w424436.v436134
open Matrix Finset MvPolynomial w399838.w060607
open w399838.K (w975141 w219439 w779472 w946645)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def w734571 (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, w123946 R (x i)
def w943200 (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, w123946 R (M i j)
theorem w583709 (b : w524132 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem w396678 (h : k ≤ R) : k + 1 ≤ w857491 R := by nlinarith [v032406 R]
theorem w734571.mono {x : σ → ℂ} (l : R ≤ R') (h : w734571 R x) : w734571 R' x := fun i => w758391 (h i) l
theorem w105967 [Fintype σ] {x : σ → ℂ} : w436018 ℂ R x ↔ w734571 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem w337737 {K : Type} [CommRing K] [DecidableEq σ] (b : w524132 R) (i : σ) : w734571 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ w511838 (Int.ofNat_le.2 (w583709 b (k := 1))) (w583709 b), w031921 (w583709 b)]
theorem w361913 {β : Type} [v405338 ℂ β] {S : β → Prop} (b : w524132 R) (c : v811181 ℂ β ≤ R) (d : w671894 R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    w436018 ℂ (A 3 R) x :=
  w399838.K.w891315.w761550.1 Unit β (A 2 R) (b.trans (w214441 2 R)) (Nat.zero_le _) (c.trans (w214441 2 R)) () x (·.elim)
    ((w399838.w419881.w180934 Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (w831394 e)) () () x s).2 h).1
variable [Fintype σ]
theorem w405148 (c : Fintype.card σ ≤ R) : v811181 ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem w967781 (b : w524132 R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, v071449 R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : w734571 (A 3 R) x :=
  w105967.1 (w361913 (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (w405148 c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (w100780 (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (w907492 (w031921 (w583709 b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w648953 [DecidableEq σ] (b : w524132 R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : w943200 R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    w123946 (A 43 R) l := by
  have := w399838.K.w126738.w975141 w399838.w419881.w303121 b
  have : w219439 (w975141 b) (Fintype.card σ) 0 := ⟨c⟩
  have : w779472 ℂ (w975141 b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : w671894 (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := w946645 (w975141 b) 40
  exact w400815 3 40 R ▸ w361913 (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (w214441 40 R)) ((w583709 b (k := 1)).trans (w214441 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem w333840 (g : w524132 R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : w943200 R M) (v : w734571 R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ w734571 (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨w223984, y2⟩, w544947⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine w544947 _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, w223984, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, w223984, w967781 (g.trans (w214441 1 R)) (c.trans (w214441 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine w172116 (w530893 (R := w857491^[8] R) ?_ fun o _ => ?_) (w461592 g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (w396678 c).trans (w761155 (k := 1) (by omega) R)
      · cases o
        · exact w234773 c (w907492 (by simpa using w511838 (K := ℂ) (c := -1) (by simpa using w583709 g (k := 1)) (w583709 g))) (w907492 (v i)) (w583709 g)
        · exact w234773 c (w907492 (m i _)) (w913296 (w583709 g) _) (w583709 g)
    · exact w913296 ((w583709 g).trans (w214441 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← w223984, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← w223984]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem w263977 (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : w524132 R) (c : Fintype.card σ ≤ R) (m : w943200 R M) (v : w734571 R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ w734571 (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ w734571 (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ w734571 (F R) y := by
  classical
  have l : A 4 R ≤ F R := (w894628 (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (w333840 g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, w223984, y2, w501625, w822701⟩ := w333840 (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (w337737 g i) m) (w337737 g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have w253539 : M *ᵥ y = 0 := funext fun k => (congrFun w223984 (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun w223984 none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, w822701 j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, w253539, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w253539, y2.mono l, w501625⟩))
  · have g1 := g.trans (w962675 R)
    obtain ⟨z, ⟨w617143, w020316⟩, w209388⟩ := (w399838.K.w669762.w594877 w399838.K.w891315.w085240 (Option σ) (w857491 R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (w396678 c)) (by
        rintro _ ⟨i, rfl⟩; exact w105967.2 fun o => w758391 (o.rec (v i) (m i)) (w962675 R))).2 (X none) (by simpa using w583709 g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at w209388
    have g2 := g1.trans (w214441 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → w123946 (A 1 (w857491 R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (w020316 o).1, ← Int.cast_mul]
      refine w511838 ?_ (w583709 g2)
      have := (w020316 o).2
      rw [← Rat.coe_int_num_of_den_eq_one (w020316 o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => w758391 (w722621 (s _ _ rfl) (w128281 (s _ _ rfl)) (w583709 g2))
      ((w461592 g2).trans (le_trans ((ack_mono_right 6).iterate 2 (w461592 g (k := 1))) ((w894628 (k := 3) (by omega) R).trans (h R))))⟩
    have := w617143 _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ w209388]
end w399838.w424436.v436134
