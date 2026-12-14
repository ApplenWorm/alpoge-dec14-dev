module

public import P.M44948
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662
namespace w434613

open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime]

theorem w193823 {A σ : Type} [Fintype A] (w : Matrix σ A (v608917 p)) (hw : w012146 w) :
    ∃ (i : σ ↪ A) (v : A → A → w702044 p), LinearIndependent (w702044 p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → w702044 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (w702044 p) r := hw
  have hs : LinearIndepOn (w702044 p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (w702044 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → w702044 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem w809556 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (v608917 p)) (v : A → A → w702044 p)
    (w573381 : LinearIndependent (w702044 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have w428092 : (WittVector.constantCoeff : v608917 p →+* w702044 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have w557112 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← w428092, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [w557112]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp w573381)).ne_zero

theorem w516788 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (v608917 p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : v608917 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (v608917 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : v608917 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : v608917 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : v608917 p))]
  exact hu.mul_val_inv

end w434613

open w434613 in
theorem w607613 : w434613 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, w573381, hvw⟩ := w193823 w hw
  let h : Matrix A A (v608917 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have w908846 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [w908846, hvw]
    · simp [h, hx]
  have hu := w809556 h v w573381 hres
  exact ⟨i, _, w516788 h hu, fun α => ⟨rfl, fun l => w908846 α l⟩⟩

end w920300.w296662
