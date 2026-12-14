module
public import P.M75388
public import P.M28587

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w912193 {M : ℕ} {p : w034115 g → Prop}
    (root : p (algebraMap ℂ (w034115 g) (w794249 M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (w034115 g) q))
    (theta : ∀ c, p (w252331 M c)) (gradient : ∀ E, p (w829896 M E))
    (add : ∀ F G, F ∈ w666587 g M → G ∈ w666587 g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ w666587 g M → G ∈ w666587 g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ w666587 g M → p F → ∀ (f : Frame g M) (i : w594081 g),
      p (w637918 (Function.update (fun s => w252331 M (f s)) i F))) :
    ∀ F ∈ w666587 g M, p F := by
  let S : Subalgebra ℚ (w034115 g) :=
    { carrier := {F | F ∈ w666587 g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : w666587 g M ≤ S := by
    refine sInf_le ⟨⟨w536690 M, root⟩, fun c => ⟨w343485 M c, theta c⟩,
      fun E => ⟨w740119 M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨w233715 hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def w418690 (g M : ℕ) (F : w034115 g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → w034115 g),
    (∀ d, G d ∈ w666587 g M ∧ w912376 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem w575601 {M k : ℕ} {H : w034115 g} (hH : H ∈ w666587 g M)
    (hk : w912376 k H) : w418690 g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, w583883 j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem w458924 (M : ℕ) : w418690 g M 0 :=
  w575601 (zero_mem _) (w583883 0)

private theorem w205906 (D E : ℕ) (G : ℕ → w034115 g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem w920694 {M D : ℕ} {G : ℕ → w034115 g}
    (h : ∀ d, G d ∈ w666587 g M ∧ w912376 d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ w666587 g M ∧ w912376 d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, w583883 d⟩

private theorem w418690.add {M : ℕ} {F G : w034115 g} (hF : w418690 g M F) (hG : w418690 g M G) :
    w418690 g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (w920694 hA d).1 (w920694 hB d).1, (w920694 hA d).2.add (w920694 hB d).2⟩
  · rw [Finset.sum_add_distrib, w205906, add_comm D E, w205906]

private theorem w410115 {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → w034115 g)
    (h : ∀ i ∈ s, w418690 g M (f i)) : w418690 g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w418690 g M) (fun _ _ => w418690.add) (w458924 M) h

private theorem w939544 (v : w594081 g → w034115 g) (i : w594081 g)
    (F G : w034115 g) : w637918 (Function.update v i (F + G)) =
      w637918 (Function.update v i F) + w637918 (Function.update v i G) := by
  have key : ∀ H : w034115 g, w999892.v882934 (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : w594081 g => w999892.w459871 (w144373 g) (Pi.single t 1) (v s))
        i (fun t => w999892.w459871 (w144373 g) (Pi.single t 1) H)).det := by
    intro H
    unfold w999892.v882934
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have w908846 : (fun t => w999892.w459871 (w144373 g) (Pi.single t 1) (F + G)) =
      (fun t => w999892.w459871 (w144373 g) (Pi.single t 1) F) +
        fun t => w999892.w459871 (w144373 g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold w637918
  rw [key, key, key, w908846, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem w986121 (v : w594081 g → w034115 g) (i : w594081 g) {ι : Type*}
    (s : Finset ι) (A : ι → w034115 g) : w637918 (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, w637918 (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => w637918 (Function.update v i F))
    (w939544 v i)) A s

private theorem w598961 (q : ℚ) : w912376 0 (algebraMap ℚ (w034115 g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g)]
  exact w817499 _

theorem w047631 (g M : ℕ) : w921191 g M := by
  intro F hF
  refine w912193 (p := w418690 g M)
    (w575601 (w536690 M) (w817499 _))
    (fun q => w575601 (Subalgebra.algebraMap_mem _ q) (w598961 q))
    (fun c => w575601 (w343485 M c) (w246717 M c))
    (fun E => w575601 (w740119 M E) (w808388 M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact w410115 _ _ fun d _ => w410115 _ _ fun e _ =>
      w575601 (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [w986121]
    refine w410115 _ _ fun d _ => w575601 (w233715 (hA d).1 f i)
      (w602954 (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using w246717 M (f s)

def w104117 (g M d : ℕ) : Submodule ℂ (w034115 g) :=
  Submodule.span ℂ {F | F ∈ w666587 g M ∧ w912376 d F}

end w439130.w611278
