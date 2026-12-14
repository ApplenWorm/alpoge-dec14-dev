import P.M08066
import Q.M54411
import P.M59699

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

theorem w345637 (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (w759676.w058437 p x₀ y) = w759676.w058437 p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [w759676.w058437]
  · simp only [WittVector.map_coeff, w759676.w058437, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def w380395 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  w759676.w058437 p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else w759676.w058437 p 1 fun j => y (i, j))

private theorem w092330 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (w380395 p y n i₀ i) = w380395 p (fun v => g (y v)) n i₀ i := by
  unfold w380395
  split_ifs <;> simp [w345637]

private def w615160 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : w759676.w049458 R s m :=
  (w380395 p (X : Fin s × Fin m → w759676.w049458 R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem w058014 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    w759676.w193775 p R m e i₀ = aeval (w615160 p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem w799625 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    w790130 (w075054 (R := R) (w759676.w087422 p (s := s) (m := m))) 0 m
      (w759676.w058437 p (A := w759676.w049458 R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [w759676.w058437] using
      (w075054 (R := R) (w759676.w087422 p (s := s) (m := m))).one
  · simp only [w759676.w058437, WittVector.coeff_mk]
    split_ifs with h
    · refine w577907 _ (le_of_eq ?_)
        (w035019 (R := R) (w759676.w087422 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [w759676.w087422]
      push_cast
      ring
    · exact zero_mem _

private theorem w950772 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (w759676.w049458 R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (w380395 p (X : Fin s × Fin m → w759676.w049458 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      w603586 (w759676.w087422 p) (w759676.w087422 p v : ℤ) := by
  have hm := w577907 (R := R) (w759676.w087422 p (s := s) (m := m))
  have h1 : w790130 (w075054 (R := R) (w759676.w087422 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else w759676.w058437 p (A := w759676.w049458 R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact w265716.toR hm w265716.v122109
    · exact w799625 p v.1
  have h : w790130 (w075054 (R := R) (w759676.w087422 p (s := s) (m := m))) 0 m
      (w380395 p (X : Fin s × Fin m → w759676.w049458 R s m) n i₀ v.1) := by
    rw [w380395]
    simpa only [add_zero] using w790130.mul hm (w790130.pow hm (w799625 p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [w759676.w087422]
  push_cast
  ring

theorem w145213 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : w759676.w049458 R s m) :
    (∀ N, w821299 (w759676.w087422 p) N Q →
        w821299 (w759676.w087422 p) N (w759676.w193775 p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (w759676.w193775 p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (w759676.w193775 p R m e i₀ Q) =
          eval₂ f (fun v => ((w759676.w058437 p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else w759676.w058437 p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (w759676.w049458 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (w759676.w049458 R s m)).injective p
    rw [← w200735] at hQ ⊢
    rw [w058014]
    exact w338339 _ _ _ (fun v => w950772 p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        w615160 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨w615160 p K m e i₀ v, by
        rw [w615160, w615160, ← WittVector.map_coeff, w092330]
        simp [map_X]⟩
    rw [w058014, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, w615160 p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (w759676.w049458 R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (w759676.w193775 p R m e i₀ Q) = _
    rw [w058014, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, w615160, ← WittVector.map_coeff, w092330]
    simp [w380395]

end w403962.w506519
