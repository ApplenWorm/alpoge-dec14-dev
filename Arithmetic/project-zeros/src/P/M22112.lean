module
public import P.M80458

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w033922.w376515

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w517856 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : w131897 → Γ} (hX : w369767 X) (e : Γ ≃ Δ) :
    w369767 fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem w436517 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : w778835 D q)
    (j : D) : b.repr (w883580.Field.w136914 b x) j = ((x j).val : ℤ) := by
  rw [w883580.Field.w136914, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w909211 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : w778835 D q) : w909024 b M (w883580.Field.w136914 b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [w909024, w436517 b, Int.cast_natCast]

theorem w828139 {N Q : ℕ} [NeZero (N * Q)] (w068227 : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul w068227).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem w130595 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (w698149 : ι → w131897 → w778835 E.w.D q') (hU : w369767 fun o b => w698149 b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    w369767 fun o => ((fun b => E.v163401 r (w698149 b) o), fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)) := by
  subst hq
  have w068227 : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → w778835 E.w.D (N * E.P ^ r)) → (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact w828139 w068227 (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → w778835 E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := w517856 hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, w541013.v163401, w909211]
