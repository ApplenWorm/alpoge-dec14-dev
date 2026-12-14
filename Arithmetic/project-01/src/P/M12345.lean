import P.M12966
import P.M79885

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w903564

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem w251555 {r r' : ℝ} (h : r ≤ r') : w714333 p K n w r ≤ w714333 p K n w r' :=
  Submodule.map_mono fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w732725 : (1 : S) ∈ w714333 p K n w 0 := by
  have h := w539713 (Submodule.zero_mem (w271546 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem w346921 {r r' : ℝ} {y z : S} (hy : y ∈ w714333 p K n w r) (hz : z ∈ w714333 p K n w r') :
    y * z ∈ w714333 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, w294710 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def w680782 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ w714333 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem w081566 {r r' : ℝ} (h : r ≤ r') : w680782 p K n w σ r ≤ w680782 p K n w σ r' :=
  fun _ hg I => w251555 h (hg I)

theorem w878633 : (1 : MvPolynomial σ S) ∈ w680782 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact w732725
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem w414096 {r : ℝ} {s : S} (hs : s ∈ w714333 p K n w r) : (C s : MvPolynomial σ S) ∈ w680782 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem w437176 (v : σ) : (X v : MvPolynomial σ S) ∈ w680782 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact w732725
  · exact Submodule.zero_mem _

theorem w768173 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ w680782 p K n w σ r)
    (hh : h ∈ w680782 p K n w σ r') : g * h ∈ w680782 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => w346921 (hg x.1) (hh x.2)

theorem w295077 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ w680782 p K n w σ r) (k : ℕ) :
    g ^ k ∈ w680782 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using w878633
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w768173 ih hg

theorem w261075 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ w680782 p K n w σ (r i)) : ∏ i ∈ s, g i ∈ w680782 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w878633
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w768173 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem w180305 {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ w680782 p K n w σ (wt v * t)) :
    aeval f F ∈ w680782 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have w728137 := w261075 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => w295077 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine w081566 (le_of_eq ?_) w728137
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def w057328 (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ w680782 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem w057328.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : w057328 p K n w σ N c t A)
    (hB : w057328 p K n w σ N c t B) : w057328 p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine w180305 _ _ _ t (w439130.w966260.w451509.Loc.w679742 p c j) ?_
  rintro ⟨b, i⟩ w573381
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j w573381)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w439130.w966260.w451509.Loc.w176423] using hA i hi
  · simpa [w439130.w966260.w451509.Loc.w176423] using hB i hi

theorem w057328.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : w057328 p K n w σ N c t A)
    (hB : w057328 p K n w σ N 0 t B) : w057328 p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := w439130.w966260.w451509.Loc.w362952 p c 0 j
  rw [add_zero] at h
  refine w180305 _ _ _ t h ?_
  rintro ⟨b, i⟩ w573381
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j w573381)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w439130.w966260.w451509.Loc.w176423] using hA i hi
  · simpa [w439130.w966260.w451509.Loc.w176423] using hB i hi

theorem w057328.v078602 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, w057328 p K n w σ N c t (A i)) : w057328 p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end w903564

open w903564 in
theorem w329651 : w903564 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have w428092 : ∀ (a : WittVector p S) (c' : ℕ), w130144 p K (m + 1) w c' a →
      w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact w414096 (ha j hj)
  have huni : ∀ k, w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) 0 t (w317477 p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using w437176 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * w317477 p (fun _ : κ => m + 1) S k) := fun l =>
    (w428092 _ _ (hx l)).add (w057328.v078602 _ _ fun k _ => (w428092 _ _ (hν l k)).mul (huni k))
  suffices h : w578634 p m x ν Q ∈ w680782 p K (m + 1) w (v973332 fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold w578634 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have w728137 := w261075 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => w295077 (hX v.1.1 v.1.2 v.2) (a v)
  refine w081566 ?_ w728137
  have w795580 := w606670.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * v957260 p 1 a := by
        rw [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [w269440, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left w795580 (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end w439130.w078010
