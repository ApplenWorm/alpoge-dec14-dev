import P.M32477
import P.M84672
import P.M32968

set_option autoImplicit false
namespace w675311.D
open MvPolynomial
theorem w613291 : w211197 → v698914 → w341739 := by
  intro o w130284 N n d a b K _ _ O I m w942729 R _ _ x w511031
  obtain ⟨-, p0, w974855, e, cn⟩ := w130284 N n d a b K O I m w942729
  obtain ⟨ev, w000881⟩ : ∃ ev : v288669 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : v288669 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have w417174 : ∀ i, ev (X i) = x i := fun i => by rw [← w000881, map_X, aeval_X]
  have w164545 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← w000881, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : v288669 N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ w156835 (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((w511031.1 _ k (h.map _)).2 ((w000881 f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.w727006 N n O _).2 w942729).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (w974855 l))
  obtain ⟨V, v1, v2, v3⟩ := v999912.w290733 ev w164545 p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.w074002.w657628 ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, w747348, w583709, w462446⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← w000881]
        exact (w511031.1 _ _ q).1 t)
      have := (w511031.1 _ _ (q.sub ((w747348.map _).C_mul c))).1 w462446
      rw [map_sub, w000881, map_mul ev, map_pow, map_mul, aeval_C, w000881, sub_eq_zero] at this
      exact ⟨c, f₀, w747348, w583709, this⟩) (B.w074002.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [w164545, w164545]; exact map_div₀ _ _ _⟩) (by simp only [w417174]; exact w511031.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [w000881]; exact v3⟩
  rw [w000881, ← w417174, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => w974855 i (p0.mem_of_pow_mem k c)
end w675311.D
