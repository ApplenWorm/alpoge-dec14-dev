import P.M30886
import P.M31799

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 w439130.V

section w948174
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S] [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def w394934 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (w548977 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem w206148 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    w394934 p K n r w * w394934 p K n r w' ≤ w394934 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, w256183 hP hQ, by simp⟩

private theorem w041055 (hL : v748001.w800262) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S) :
    (1 : S) ∈ w394934 p K n r 0 * v748001.w714333 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact w439130.w966260.w279396.w260593 1 1

private theorem w149551 (hL : v748001.w800262) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ w394934 p K n r w * v748001.w714333 p K n (fun _ : Unit => u) w)
    (ht : t ∈ w394934 p K n r w' * v748001.w714333 p K n (fun _ : Unit => u) w') :
    s * t ∈ w394934 p K n r (w + w') * v748001.w714333 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (w206148 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem w631187 (hL : v748001.w800262) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ w394934 p K n r w * v748001.w714333 p K n (fun _ : Unit => u) w) (e : ℕ) :
    s ^ e ∈ w394934 p K n r (e * w) * v748001.w714333 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using w041055 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := w149551 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem w642611 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ} (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((w317477 p (fun _ : κ => m + 1) (w966260.v542217.w007973 K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (w317477 p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (w317477 p (fun _ : κ => m + 1) (w966260.v542217.w007973 K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [w317477, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2) (⟨(i, k), hk'⟩ : v973332 fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (w317477 p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [w317477, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : v973332 (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : v973332 fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine w548559.w763967.1 ?_ j hj
  rw [map_mul, map_mul, w548559.w763967.2 hY, w548559.w763967.2 hU]

omit [CharP K p] in
private theorem w427623 {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ} (hj : j < n) :
    (r i * u).coeff j ∈ w394934 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      v748001.w714333 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have w512847 : ∀ k < m + 1, (w317477 p (fun _ : Unit => m + 1) K ()).coeff k ∈
      w271546 p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [w317477, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine w606670.2 fun a ha => le_of_eq ?_
    rw [w423200.1 (w439130.w966260.w279396.w143506 (p := p) (K := K) _) a ha]
    simp only [w269440]
    ring
  have h1 := (w439130.w966260.w279396.w795352 (p := p) (K := K) (dep := fun _ : Unit => m + 1) (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w439130.w966260.w279396.w856272 m (v973332 fun _ : κ => m + 1) 1 1 _ w512847) j hj'
  have h2 := (w439130.w966260.w279396.w905101 (p := p) (K := w966260.v542217.w007973 K (m + 1) Unit) (m + 1) m i).mul
    (w439130.w966260.w279396.w770865 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (w317477 p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [w439130.w966260.w279396.w333508, e2] at h2
  have w860464 := w439130.w966260.w279396.w058157.1 h1
  rw [e1] at w860464
  rw [w642611 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, w423200.2 fun b hb => ?_, ?_⟩ ⟨_, w860464 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact w423200.1 h2 a ha
  · change MvPolynomial.aeval (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem w942560 (hL : v748001.w800262) {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S)
    (a : v174850 fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      w394934 p K n r (v957260 p 1 a) * v748001.w714333 p K n (fun _ : Unit => u) (v957260 p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [v957260] using w041055 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have w573381 : ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : v973332 (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2) (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := w149551 hL n r u (w631187 hL n r u (w427623 r u v.1.1 v.2) e) ih
    rw [w573381]
    have hd : v957260 p 1 (Finsupp.single v e + f) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + v957260 p 1 f := by
      simp [v957260, Finsupp.weight_single, w269440]
    rwa [hd]

end w948174

theorem w029640 (hL : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S) (u : WittVector p S)
    {c : ℕ} (hu : v748001.w130144 p K n x c u) (k : ℕ) :
    w712334 p K n k (fun i => r i * u) ≤ w712334 p K n k r * v748001.w714333 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      v748001.w714333 p K n (fun _ : Unit => u) d ≤ v748001.w714333 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → w394934 p K n r d ≤ w712334 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨w910113.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩
    · rw [w423200.1 hP a ha]; exact h1
    · rw [w423200.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have w350689 := w910113.1 hP.1 a ha
  have w158765 := w606670.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ w350689 w158765) (hB _ w158765) (w942560 hL r u a))


end w439130.w078010
