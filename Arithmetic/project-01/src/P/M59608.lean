import P.M93984
import P.M84672

set_option autoImplicit false
namespace w675311.B
open MvPolynomial
theorem w781201 : w639336 → w599392 := by
  intro o N n d K R _ _ _ _ O π I x w269440 ir m w942729 w511031
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I w269440 m w942729 π ir
  obtain ⟨ev, w000881⟩ : ∃ ev : v288669 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : v288669 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have w417174 : ∀ i, ev (X i) = x i := fun i => by rw [← w000881, map_X, aeval_X]
  have w164545 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← w000881, map_C, aeval_C]
    rfl
  have w513829 : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => w000881 f ▸ w511031.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.w727006 N n O _).2 w942729).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, w490815⟩ := w074002.w290733 ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((w513829 f k h).2 z))) (w164545 π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (w513829 f k h).1 z) h
      have := (w513829 _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* v288669 N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, w164545, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (w074002.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [w164545, w164545]; exact map_div₀ _ _ _⟩) (by simp only [w417174]; exact w511031.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [w000881]; exact w490815⟩
  rw [w000881, ← w417174, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end w675311.B
