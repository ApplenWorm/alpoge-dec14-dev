import P.M56513
import P.M99338
import P.M82260
import P.M15162
import P.M56503
import P.M48423

namespace w630365.w167906.w730583

open CategoryTheory AlgebraicGeometry MonObj w387988.w430892 MvPolynomial

private theorem w931704 (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.v294081 K} {p : S.G.v294081 S.E} (hp : p ∉ S.w213036 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.w213036 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.w785189 (S.w213036 P) p := fun h => hp ((S.w223748 P p).1 h)
  unfold w192698.w785189 at h
  push Not at h
  exact h

theorem w931509 (S : w192698) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} (w512847 : S.w213036 Z = Set.univ) {H₀ : AddSubgroup (S.G.v294081 S.E)}
    (w004413 : S.w448409 H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, w901225⟩ := w004413
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.v294081 S.E ⧸ H₀) := Fintype.ofFinite _
  have w421624 : ∀ c p : S.G.v294081 S.E, p ∈ S.w213036 (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [w192698.w686111.w149171, w901225]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have w313712 : ∃ c : S.G.v294081 S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc w566506 using fun c => w931704 S ((w421624 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.v294081 S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.w223748 Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.v294081 S.E ⧸ H₀)))
        (hqc _ p ((w421624 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.w213036 Z := w512847 ▸ Set.mem_univ _
    exact w566506 c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := w313712
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem w073509 (w331879 : w273253) (w290048 : w351732) (presentation : v897773)
    (w634787 : w698173) (w058790 : w366495) (K : w186652) [NumberField K] (A : w864268 K)
    (m : ℕ) (hm : m ≠ 0) (P : A.v294081 (algebraMap K v864631)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := w331879 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (w827606.v915263 c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := w827606.w398425 w290048 presentation c
  have hirr := w743285.w539528 w634787 hρ hΛ hf
  obtain ⟨w871030, _, _, o, ξ, w938824, w117854, hadj, hξ⟩ := w743285.w278811 (E := v864631) hρ hirr
  have hgen := w743285.w994200 (ω := ω) hρ hΛ w938824 w117854 hadj
    fun q e hq => w743285.w537941 hρ hirr w938824 hξ hq
  have : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : w192698 :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := v864631 }
  obtain ⟨K₀, _, _, _, _, Z, -, w512847⟩ := S.w976134 w058790 (K := w871030) hgen
  obtain ⟨H₀, w004413⟩ := w058790 S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := w931509 S w512847 w004413
  obtain ⟨-, -, w157548, -⟩ := w004413
  obtain ⟨s, -, hs⟩ := w157548 m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end w630365.w167906.w730583
