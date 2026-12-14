import P.M71333

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial w351061 Height w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

private theorem w903527 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem w231464 {σ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem w992114 {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    w439130.V.w021680 c x (rename Sum.inr f) = aeval x f := by
  rw [w439130.V.w021680, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem w983447 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem w263139 {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (v882934 fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [v882934, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w983447, pderiv_map,
    aeval_map_algebraMap]

private theorem w335160 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    w439130.V.w021680 c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, w992114]

private def w727856 (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : v963597 σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem w689351 {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (w727856 σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem w331423 : w343747 := by
  intro F _ _ σ _ _ r g ρ x v hρ hx w573381
  obtain ⟨w579418, w083319, w637352, htan⟩ := w573381
  have : IsEmpty (w727856 σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, w718181 (w727856 σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (w335160 _ x l (ρ i))
  refine ⟨w727856 σ ρ, Empty.elim, Matrix.of fun k => v ((w727856 σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => w231464 g, fun i => w903527 Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (w992114 _ x (ρ i)).trans (w579418 i), ?_, ?_, w637352, tangent, ?_, ?_⟩,
    rfl, by simp only [v319926, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (w263139 _ ρ x).trans_ne w083319
  · refine ⟨fun i hi => absurd (w689351 ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact w689351 ρ l
  · intro i j
    simp only [Matrix.of_apply, w637352, (w727856 σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (w689351 ρ i) hi⟩

end w439130.v819083
