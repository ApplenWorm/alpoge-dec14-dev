import P.M70067
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C
open MvPolynomial Module Matrix w901613.w546555
open E291425 (w687479 w704041 w042895)
open w955610 (v818239)
noncomputable section
variable {f : w463224 2} {R n J m : ℕ} {ι : Fin 3 → v288669 1} {q : v288669 2} {A : Fin 2 → v288669 2}

theorem w177507 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := w161764 (w938509 h) hn le_rfl
theorem w935568 {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (w506559 j k _).symm.trans_le (w566885 _ (h.trans (Nat.le_add_right _ _)))
theorem v387518 : w720146 := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (E291425.v838904.w264874 _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [w901613.w546555.comp, E291425.v838904.w238339, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [w901613.w546555.comp, E291425.v838904.w603443, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (E291425.w399216 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem v038902 (f : w463224 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.v655958, ← ih]; rfl
theorem w795709 (ι : Fin 3 → v288669 1) (t : w480226 1) (G : v288669 2) : eval (v749107 ι t) G = eval t (bind₁ ι G) := (w901613.w979088 _ _ _).symm
theorem v456779 (h : w682678 m ι q) {G : v288669 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (w448229 w687479 m ι q h).1 G (w042895.w647353 g n).1
theorem w143913 {e : ℕ} (a : w954675 e A) (c : Fin 2 → w687479) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ w687479 e).smul_mem _ (a i)
theorem w879383 (h : w682678 m ι q) {e : ℕ} (a : w954675 e A) : v593690 0 ι A ↔ w562726 A q := by
  have k : ∀ c : Fin 2 → w687479, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, w450000, x0, x1, w838305⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((v456779 h (w143913 a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans w450000))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (v456779 h (w143913 a _)).1 ((k _).trans (by simpa only [← e] using w838305))⟩
theorem w375684 (h : w682678 m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem v593690.le (h : w682678 m ι q) {e : ℕ} (a : w954675 e A) (i : LinearIndependent w687479 A) (d : v593690 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (w879383 h a).1 d
  ((w375684 h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (w143913 a c).totalDegree_le
theorem w151962.v812981 (c : w151962 f R) {S : Finset ℕ} {G : v288669 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem w151962.w767529 (c : w151962 f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).v585129)
theorem w151962.v207764 (c : w151962 f R) {S : Finset ℕ} {G : v288669 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.w767529 S).trans (c.v812981 g fun j a => ⟨h j a, k j a⟩))
theorem w201609.w975546 (c : w201609 f n J) : 0 < c.D := (c.pr 0).v585129.trans_le (c.le 0 (Nat.zero_le _))
theorem w201609.w499190 (c : w201609 f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.w942729.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.w975546)).trans c.w641148))
theorem w201609.w756520 (c : w201609 f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.w499190 ((w560616 2 k ((Le.v570375 d).pow (Le.v570375 h))).trans l)
theorem w670847 (f : w463224 2) {k : ℕ} {y : w480226 2} (h : eval y (f.pow k).v511422 = 0) : ∃ s, eval (f.v987712^[s] y) f.v511422 = 0 := by
  rw [f.w784136, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.w529610 s y ▸ ((f.pow s).w506261 y _).symm.trans h⟩

end
end w456828.C
