module
public import P.M45519
public import P.M55965

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial

variable {S : w192698} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w299455 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', w465852 hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem w402582 {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem w541727 (H : Set (S.G.v294081 S.E)) (f : K →ₐ[S.E] L) {X : S.G.v294081 K} (h : S.w785189 H X) :
    S.w785189 H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq w307406
  have h1 := h q e hq w307406
  obtain ⟨u, hu, hrep⟩ := w473788.v294081.v753664.w317189
    (S.G.w508735 S.homogeneous (f.restrictScalars S.k) (w473788.v294081.w627354 X))
    (w473788.v294081.w627354 (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, w465852 hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem w143142 (H : Set (S.G.v294081 S.E)) {s : S.G.v294081 S.E} (hs : s ∈ H) : S.w785189 H (S.const K s) := by
  have h0 : S.w785189 H s := fun q e hq w307406 => w307406 s hs
  have h1 := w541727 S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem w956090 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.v294081 M} {H : AddSubgroup (S.G.v294081 S.E)} (hH : S.w213036 δ = H) {X : S.G.v294081 K}
    (hX : S.w785189 (H : Set (S.G.v294081 S.E)) X) {p : S.G.v294081 S.E} (hp : X.w440010 S.E p) : p ∈ H := by
  have h : S.w785189 (S.w213036 δ) p := fun q e hq w307406 => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.w213036 δ := (S.w223748 δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.v294081 K × S.G.v294081 S.E)}

theorem w951602
    (w513829 : ∀ (Q : S.G.v294081 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.v753664 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.v294081 S.E, q.v753664 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.v294081 S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := w473788.v294081.v753664.v283658 (w473788.v294081.w627354 c)
  have hc : (S.const K c).v753664 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (w473788.v294081.w627354 c)
  obtain ⟨q, hq, w941490⟩ := w513829 _ _ hc b hb (by simpa using hcb)
  have hq' : q.v753664 c.1.rep := by simpa using hq
  rwa [w473788.v294081.v753664.ext hq' (w473788.v294081.w627354 c)] at w941490

omit [IsScalarTower S.k S.E K] in
theorem w602452
    (w513829 : ∀ (Q : S.G.v294081 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.v753664 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.v294081 S.E, q.v753664 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.v294081 K} {p : S.G.v294081 S.E} (w512847 : Z.v753664 ζ) (hp : p.v753664 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, w941490⟩ := w513829 Z (fun l => X l) (by simpa using w512847) o hΛ (by simp [hxo])
  have hq' : q.v753664 x := by simpa using hq
  rwa [w473788.v294081.v753664.ext hq' hp] at w941490

end w387988.w430892.w525055
