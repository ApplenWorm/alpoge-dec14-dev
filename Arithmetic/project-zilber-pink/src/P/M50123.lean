module
public import P.M72451
public import P.M02695
public import P.M07723

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.w883580.Field.w583975 {R : Type} [CommRing R] {M : v747052 R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [v747052.Sub.v186788, v747052.Sub.v279948]
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact A.1.smul_mem c hx

theorem w157050 (ι : 𝓞 L →+* w637941 P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * w264314 h.ω ι κ = w264314 h.ω ι κ' * (v675756 h.ω t).map (Int.castRingHom (w637941 P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : w637941 P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, w264314, v675756, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem w789542 (ι : 𝓞 L →+* w637941 P) (a : 𝓞 L) :
    w264314 h.ω ι κ * (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (w637941 P)) =
      ι a • w264314 h.ω ι κ := by
  rw [← w157050]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (w637941 P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem w301332 (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (w637941 P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.w738573 P (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : w837720 ℚ (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = v675756 h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (w671212 h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact w583975 _ _

theorem w129038 {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (w637941 P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((v675756 h.ω t).map (Int.castRingHom (w637941 P)))).map
        ((v675756 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (w637941 P))) ≤
      X.map ((v675756 h.ω t).map (Int.castRingHom (w637941 P))) := by
  have hc : (v675756 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (w637941 P)) *
      (v675756 h.ω t).map (Int.castRingHom (w637941 P)) =
      (v675756 h.ω t).map (Int.castRingHom (w637941 P)) *
        (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (w637941 P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← w919850, ← w919850, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [v747052.Sub.v708928, hc, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (hX a)

open Classical in
theorem w831149 (hP : w767388 L P) (s : Finset (𝓞 L →+* w637941 P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (w637941 P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (w637941 P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (w475624 (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      w379014 (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let w117315 : Matrix s s (w637941 P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit w117315 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (w637941 P) (w637941 P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have w557112 : IsUnit w117315.det := (Matrix.isUnit_iff_isUnit_det w117315).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = w117315.submatrix id eqv := by
    ext ι j
    simp [w117315]
  refine ⟨w117315⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ w557112, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ w557112,
      Matrix.submatrix_one_equiv]

theorem w443042 (hP : w767388 L P) (s : Finset (𝓞 L →+* w637941 P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((v675756 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (w637941 P))) ≤ Y) :
    ∑ ι ∈ s, w322504.w553964 (M := (h.A.res P).M) (Y.map (w264314 h.ω ι κ')) = w322504.w553964 (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.w831149 hP s hs
  let w555645 : Matrix (κ' × s) (κ' × h.D) (w637941 P) :=
    (1 : Matrix κ' κ' (w637941 P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let w628812 : Matrix (κ' × h.D) (κ' × s) (w637941 P) := (1 : Matrix κ' κ' (w637941 P)) ⊗ₖ W
  have w342768 : w628812 * w555645 = 1 := by
    simp only [w628812, w555645]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have w908846 : ∀ (p : κ' × s) q, w555645 p q = w264314 h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [w555645, w264314, hk]
  have hlg : w322504.w553964 (M := (h.A.res P).M) (Y.map w555645) = w322504.w553964 (M := (h.A.res P).M) Y := by
    refine le_antisymm (w322504.w300050 _ _) ?_
    calc w322504.w553964 (M := (h.A.res P).M) Y = w322504.w553964 (M := (h.A.res P).M) ((Y.map w555645).map w628812) := by
          rw [v747052.Sub.v708928, w342768, v747052.Sub.v117787]
      _ ≤ _ := w322504.w300050 _ _
  have w211501 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map w555645 = v747052.Sub.v361912 fun ι : s => Y.map (w264314 h.ω ι.1 κ') := by
    apply v747052.Sub.ext
    intro y
    rw [v747052.Sub.v501117, v747052.Sub.v089462]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [v747052.Sub.v501117]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [w830422, w908846]
    · intro hy
      choose xs hxs hxy using fun ι : s => v747052.Sub.v501117.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (w637941 P) := fun j =>
        (v675756 h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (w637941 P))
      refine ⟨∑ ι : s, ∑ j, W j ι • v089970 _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact v747052.Sub.v186788.mp (hY (h.ω j)) (v747052.Sub.v501117.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have w885552 : ∀ j (p : κ' × s) q, (w555645 * R j) p q = p.2.1 (h.ω j) * w264314 h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.w789542 (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [w908846, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, v089970 _ w555645 (v089970 _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • v089970 _ (w264314 h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [w240270, w830422, w830422, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [w885552, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, w211501, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, w322504.w476142]
  exact (Finset.sum_coe_sort s fun ι => w322504.w553964 (M := (h.A.res P).M) (Y.map (w264314 h.ω ι κ'))).symm

theorem w311573 (hP : w767388 L P) (s : Finset (𝓞 L →+* w637941 P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, w322504.w553964 (M := (h.A.res P).M) ((h.w858548 ι S).map (t.map ι)) =
      w322504.w553964 (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((v675756 h.ω t).map (Int.castRingHom (w637941 P)))) := by
  have hY := h.w129038 (P := P) (h.w301332 (P := P) S) t
  rw [← h.w443042 hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold w858548
  rw [v747052.Sub.v708928, v747052.Sub.v708928, w157050]

theorem w439177 (ι ι' : 𝓞 L →+* w637941 P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    w322504.w553964 (M := (h.A.res P).M) ((h.w858548 ι' S).map (t.map ι')) =
      w322504.w553964 (M := (h.A.res P).M) ((h.w858548 ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (w637941 P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : w637941 P, x ^ (P : ℕ) = frobenius (w637941 P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (w637941 P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : w264314 h.ω ι' κ = (w264314 h.ω ι κ).map (frobenius (w637941 P) (P : ℕ)) := by
    ext k p
    simp only [w264314, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * w264314 h.ω ι' κ = (t.map ι * w264314 h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold w858548
  rw [v747052.Sub.v708928, v747052.Sub.v708928, key]
  exact h.frob P _ _

end Ext

end w883580.Field
