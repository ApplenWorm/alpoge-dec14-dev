module
public import P.M72554

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial w323727

theorem w932055 : w556550 := by
  intro G G' hGG' w571516 w890316 w531083 w050874 hSA w362630 E g γ ι _ _ c z x hc hz hx w477261
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, w163290, w023720, w519015, w435797, w736729⟩ := w612647 E.y c
  have w458656 : Y₂.Finite := (Set.finite_range E.y).subset w163290
  have w621630 : J.Finite := ((Set.finite_range c).union w458656).subset w023720
  let : Fintype Y₂ := w458656.fintype
  let : Fintype J := w621630.fintype
  let E' : w198150 := { K := E.K, τ := J, y := Subtype.val, indep := w435797 }
  have hsq := w914967 hG g
  have w417284 := w424165 hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have w688451 := w424165 hG (G g)
  have w550419 : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := w163290 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have w489680 : Fintype.card J ≤ 2 * g := by
    have w958782 : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases w023720 (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, w854558 (G g) E.y (E.y i) := (w571516 E g x x hx hx).2.2.2.2.1
  have w493939 : ∀ a : J, w854558 (G g) E.y (a : E.K) := fun a => by
    rcases w023720 a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact w968506 w417284 (hc.2.2 i)
    · obtain ⟨i, hi⟩ := w163290 h
      rw [← hi]
      exact hyi i
  have w257393 : ∀ v, w854558 (G g) E.y v → w854558 (G (G g)) E'.y v := fun v w573381 =>
    w531083 E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans w417284, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [w573381, w493939 _]⟩
      (w325191 (by
        rw [Subtype.range_coe]
        exact w736729 v (w592472 E.indep w573381)))
  have w740289 : ∀ v, w854558 g E.y v → w854558 (G (G g)) E'.y v := fun v w573381 =>
    w257393 v (w968506 w417284 w573381)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have w631577 : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have w908336 : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have w725057 : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases w023720 i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact w631577 (Sum.inr j)
    · exact w631577 (Sum.inl ⟨_, h⟩)
  obtain ⟨B, w670538, w148938, w222065⟩ := exists_linearIndependent (gen w) (Set.range z)
  have w351976 : B.Finite := (Set.finite_range z).subset w670538
  let : Fintype B := w351976.fintype
  have w314780 : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := w670538 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have w949010 : ∀ b : B, w854558 g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := w670538 b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have w144868 : ∀ k, w854558 g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have w858801 : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, w148938]
    cases k
    · exact w416535 w908336 w477261
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ w343979 using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) w725057
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => w740289 _ (w949010 b)⟩
    (w740289 _ (w144868 k)) (w858801 k)
  have w626430 := w424165 hG (G (G g))
  have w711671 : ∀ l, w854558 (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := w163290 a.2
      have ha : w854558 (G g) E.y (a : E.K) := hi ▸ hyi i
      exact w968506 w626430 (w257393 _ ha)
    | inr i => exact w968506 w626430 (w740289 _ (hc.2.2 i))
  choose P Q hP hQ w307765 hPQ using fun k b => w362630 E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      w711671⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := w417284.trans (w688451.trans (w626430.trans (w424165 hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, v992012 (G e) (R k b) := fun k b => by
    refine w586498 ?_ (w248387 (hP k b) (w524220 _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := w914967 hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => w307765 k b
  have w895817 : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (w343979 (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := w343979 none
    rw [w895817]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp w222065 (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have w724196 : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp w477261
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have w415612 := he.trans (w424165 hG e)
  obtain ⟨a', w437825, w459722⟩ := w259308 hG w890316 w050874 E c hc.2.2 w415612
    (hz.2.1.trans w415612) (Subtype.val : Y₂ → E.K) w519015 R hR (fun j => a j) (fun j => (a j).2)
    ((w724196 _ fun j => w908336 (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(w437825 j).1, w968506 ?_ (w437825 j).2⟩,
    (w724196 a' fun j => w908336 (w437825 j).1).mpr w459722⟩
  exact (w383997 hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end w439130.V.w618655.v074912
