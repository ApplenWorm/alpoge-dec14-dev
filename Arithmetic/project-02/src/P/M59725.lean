import P.M40050
import P.M54676

namespace w439130.w902588.v581810

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem w810122 (f h : F) : v048733 X f h = f * X.D h := rfl

theorem w939697 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : w076961 d a) (f : F) :
    w076961 d (a + v048733 X f) := fun c => by simp [ha c]

theorem v229450 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : w076961 d a) (u : k) :
    w076961 (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem w002687 {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [w030724 k F]

theorem w183966 (cl : w325526) {n : ℤ} {E : v211053 k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : w877358 k F, P.v494659 (-E P - n * X.K P) q := by
  rw [Frame.R, cl.w335429]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem w600473 (cl : w325526) {P : w877358 k F} {n : ℤ} {f : F} (c : k) (h : P.v494659 n f) : P.v494659 n (c • f) := by
  simpa [Algebra.smul_def] using P.w058150 cl.w633397 (P.w133803 cl.w041664 c) h

theorem w071360.add (cl : w325526) {a a' : Derivation ℤ F F} {D : Finset (w877358 k F)} {z : w877358 k F → F} {N : ℕ}
    (h : w071360 a D z N) (h' : w071360 a' D z N) : w071360 (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.w252861 k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.w252861 k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem w071360.smul (cl : w325526) {a : Derivation ℤ F F} {D : Finset (w877358 k F)} {z : w877358 k F → F} {N : ℕ}
    (h : w071360 a D z N) (u : k) : w071360 (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using w600473 cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using w600473 cl u (h.2 P hP)⟩

theorem w337047 (co : w186646) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) (i : ℤ) (w : F) :
    P.v494659 (i + X.K P) w ↔ P.v494659 i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem w021154 (cl : w325526) (co : w186646) {D : Finset (w877358 k F)} {z : w877358 k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.v121985 (z P) = 1) (w : F) :
    w071360 (v048733 X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [w183966 cl]
  simp only [w002687, w071360, w810122]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (w337047 co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (w337047 co (P.w768506 cl.w477299) _ w).2 (h.2 P hP)
  · exact (w337047 co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (w337047 co (P.w768506 cl.w477299) _ w).1 (by simpa [hP] using h P)

end w439130.w902588.v581810
