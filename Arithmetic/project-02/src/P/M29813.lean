import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w258242 : w605235 := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, w537204⟩ := hK k F X
  have hz := P.w768506 cl.w477299
  have w333658 := P.w211839 cl.w477299
  set z := P.v901826
  obtain ⟨h0, hKP⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P hz
  have w107538 := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (w169090 k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ v807956 P 0
  have reg : ∀ j, ∀ s ∈ box (v807956 P 0) V, P.v494659 0 (w656176 δ j s) := fun j s hs =>
    w866021 (p := fun s => P.v494659 0 (w656176 δ j s))
      (fun u hu q hq => by
        simpa [w406714] using P.w058150 cl.w633397 ((hloc _ _ _).1 hu) ((w107538 q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.w252861 k F P 0 _ _ h h') hs
  have w942729 : ∀ f, P.v494659 0 f → ∀ s ∈ box (v807956 P 0) V, f • s ∈ box (v807956 P 0) V := fun f hf s hs =>
    w358816 (fun u hu => (hloc _ _ _).2 (by simpa using P.w058150 cl.w633397 hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (v807956 P 0) V ⊓ w684590 δ m, w656176 δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, w190203, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.v121985 q = m := by
      obtain ⟨f, hf, w029106, ho⟩ := (w537204 (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [w670036, w221478]; omega) P
      have h1 : P.v121985 (z ^ E P * f) = m := by
        rw [cl.w633397 k F P _ _ (zpow_ne_zero _ w333658) w029106, P.w674486 cl.w633397 w333658, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ w333658) w029106, h1⟩
      have := w916034 cl.w335429 (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ w333658] using this
    obtain ⟨w087246, w105579⟩ := w107538 q (Or.inr (by omega))
    have w358612 := (w105579 m).1 (Or.inr ho.ge)
    have w862949 : ¬P.v494659 1 (δ^[m] q) := fun h => by
      have := (w105579 (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (w358612 j) fun e =>
        e ▸ (P.v089108 cl (w087246 m)).2 h
      rw [P.w428718 w190203] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (v807956 P 0) V ⊓ w684590 δ j, ∀ l, P.v494659 1 (w656176 δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨w343672 ((hloc _ _ _).2 (Or.inr (P.v976526 cl.w633397).ge)) hq,
          by simp [w921236]⟩, fun l => Or.inl (by simp [w406714])⟩
      | succ j w658672 =>
        intro hj
        obtain ⟨r, hr, h⟩ := w658672 (by omega)
        obtain ⟨t, ht, w038255⟩ := ih j (by omega) (by omega)
        have h1 : P.v494659 1 (w656176 δ j r) := by
          simpa using cl.w252861 k F P 1 _ _ (h j) ((P.v089108 cl (w087246 j)).1 (w358612 j (by omega)))
        refine ⟨r - w656176 δ j r • t, ⟨sub_mem hr.1 (w942729 _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [w527055]
          exact ⟨sub_mem hr.2 (w119205 _ ht.2), by simp [w084661, w038255]⟩
        · rw [map_sub, w084661, sub_right_comm]
          exact P.w305260 cl.w633397 cl.w252861 (h l) (by simpa using P.w058150 cl.w633397 h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.v494659 1 (w656176 δ m r) := fun h' => w862949 (by simpa using P.w305260 cl.w633397 cl.w252861 h' (h m))
    have h2 : w656176 δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.w428718 h2] at h1 h3
    exact ⟨(w656176 δ m r)⁻¹ • r, ⟨w942729 _ (P.w981085 cl h2 (by omega)) r hr.1, w119205 _ hr.2⟩,
      by rw [w084661, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, w038255⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨w580702 (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.v121985 (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.w633397 k F P _ _ (zpow_ne_zero _ w333658) (pow_ne_zero _ (inv_ne_zero h0)), P.w674486 cl.w633397 w333658, hz,
        P.v182947 cl.w633397 (inv_ne_zero h0), P.w926864 cl.w633397 h0, hKP, mul_one]
    simpa using P.w058150 cl.w633397 (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, w038255, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) w333658
    field_simp

end w439130.w902588.v878938
