module

public import P.M57892
public import P.M08672

@[expose] public section

noncomputable section
namespace w883580
namespace w668045
open w357961 Polynomial

section w828779
variable {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (s : Fin k → ℕ) (e : ℕ)

def w015576 (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.w858857 v a 0, E.w858857 v a 1)

def w390915 (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def w003187 (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def w429289 {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  w206463 (q p.1 0) ^ (p.2 : ℕ) * w206463 (q p.1 1) ^ (w003187 s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, w206463 (q u 0) ^ (3 * s u)

def w375952 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, w206463 (w015576 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (w429289 s e (w015576 E) p).coeff r) c

variable {s e}

theorem w740780 (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (w003187 s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold w003187
  omega

theorem w214088 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (w429289 s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← w740780 he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (w583652 _ _) (w583652 _ _))) (w215816 _ _ _))

theorem w904206 {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (w429289 s e q p) = w429289 s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← w740780 he p, w429289, w429289, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (w583652 _ _) (w583652 _ _))) (w215816 _ _ _),
    reflect_mul _ _ (w583652 _ _) (w583652 _ _), w037565,
    w037565, w991434]

variable (s e)

theorem w078818 (v : Fin k) (a : Fin 2) :
    (w206463 (w015576 E v a)).map (Int.castRingHom ℚ) = w206463 (w390915 E v a) := by
  simp [w206463, w015576, w390915, E.cast v, w837720]

theorem w798856 : w882052 E s = ∏ v, w206463 (w390915 E v 0) ^ s v := rfl

theorem w091833 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    w837720 ℚ (w375952 E s e) r (Sum.inl j) = w904492.w165934 (w882052 E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, w206463 (w015576 E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      w882052 E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, w078818, w798856]
  simp only [w837720, Matrix.map_apply, w375952, Sum.elim_inl, w904492.w165934]
  rw [← h, coeff_map]
  simp

theorem w162686 (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    w837720 ℚ (w375952 E s e) r (Sum.inr p) = (w429289 s e (w390915 E) p).coeff r := by
  have h : (w429289 s e (w015576 E) p).map (Int.castRingHom ℚ) = w429289 s e (w390915 E) p := by
    simp [w429289, Polynomial.map_prod, w078818]
  simp only [w837720, Matrix.map_apply, w375952, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem w900756 (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    v089970 A.M.W (w837720 ℚ (w375952 E s e)) x =
      v089970 A.M.W (w904492.w165934 (w882052 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, w040808 (e + ∑ v, s v) (w429289 s e (w390915 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [w830422, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, w040808, w091833,
    w162686]

end w828779

end w668045

end w883580
