import P.M17472
import P.M38328
import P.M02019
import P.M99863

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w398112
open w581521 w581521.L Matrix w060607 IntermediateField Module
open w581521.Top.U hiding w943200
open w581521.W (w039537 v699051)
variable {F G : Sc} {R n m : ℕ} {D H : w063846}

theorem w081909 : w659548 := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, w080042, w883369⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, w367924.w641148 (w367924.w208601 hy) f p r w883369⟩⟩
open MvPolynomial in
theorem v356608 (g : w265480 F) (un : w121271 F) (b : w524132 R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.w959494.v195999 m T) : w123946 (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ w857491^[k] R := fun k => (w583709 (k := 1) b).trans (w180749 k R)
  have v : ∀ k, 2 ≤ w857491^[k] R := fun k => (w583709 b).trans (w180749 k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → v071449 R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    w907492 (w511838 (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (w583709 b))
  have p := w530893 (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (w180749 20 R)) fun (x : Fin (m + 1)) _ =>
    w234773 (u 12) (w172116 (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (w180749 12 R)) (w791833 (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (w180749 4 R))) fun j _ =>
        w530893 (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [w913296 (w583709 b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.w959494.G fun i => c i) := fun y => by simp [← e, Top.w959494.w098241, sub_eq_add_neg]
  exact (un _ Unit (w774495 g b) (w583709 (k := 1) (w774495 g b))).1 {P} (fun _ => z) (fun _ q => q ▸ w172116 p (w578259 g b (k := 24)))
    ((((Top.w959494.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem w641148 (h : w961495 F G) (un : w121271 F) : w710439 G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | w123946 R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.v783589.w397363 R {z ∈ E | w123946 R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have w570428 : n * n ≤ A 2 R := w693945.v665522 b (w693945.v381367 l) (w693945.v381367 l)
  replace r2 : r ≤ A 5 R := r2.trans (w693945.v665522 b (w693945.w220534 b (by decide)) (w693945.ad b (w693945.ad b w570428 (w693945.v665522 b (w693945.v381367 l) k)) (w693945.w220534 b (by decide))))
  replace w570428 := w693945.ad b w570428 (w693945.w220534 b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, w560602⟩ := Top.w959494.w004534 s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (w693945.up r2).trans (h.w595379 R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, w560602⟩
  have w617143 : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨w617143, w758391 (v356608 h.1 un (w774495 h.1 b) (w570428.trans (w476376 h.1 R)) ((w693945.w857491 b r2 (w693945.up w570428)).trans (w476376 h.1 R)) q) (h.v858917 R 3)⟩
  · refine subset_adjoin _ _ ⟨w617143, w758391 (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((w693945.up (w693945.v665522 b (w693945.w220534 b (by decide)) r2)).trans (h.w595379 R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | w123946 R z} {z ∈ E | w123946 (G R) z} (fun _ a => ⟨(w560602 _ E'.2).1 a.1, w758391 a.2 (h.v858917 R 0)⟩) ((c _ E'.2).2 q)

end w399838.w424436.w398112
