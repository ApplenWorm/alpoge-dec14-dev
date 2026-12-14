import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w132026

variable {F ι : Type} [Field F] {s : ℕ}

def w684516 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem w958248 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    w684516 j a (Fin.castLE j.is_le k) = a k := by
  simp [w684516]

theorem w105616 (j : Fin (s + 1)) :
    Function.Injective (w684516 (F := F) j) := by
  intro a b h
  funext k
  rw [← w958248 j a k, ← w958248 j b k, h]

theorem w235878 (j : Fin (s + 1)) (k : Fin j) :
    w684516 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [w684516, h, Pi.single_apply, Fin.ext_iff]
  · have w713276 : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [w684516, h, w713276]

theorem w161364 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ w684516 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [w684516, h]
  · intro k
    rw [w958248]

theorem w544109 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    w849024 V C j *ᵥ a = V *ᵥ (C *ᵥ w684516 j a) := by
  rw [w849024, w161364, mulVec_mulVec]

theorem w385811 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * w849024 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ w684516 j a) := by
  rw [← mulVec_mulVec, w544109, mulVec_mulVec]

section w262670
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem w681933 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ w213331 (w849024 V C j) Φ ↔
      C *ᵥ w684516 j a ∈ w213331 V Φ := by
  simp only [w213331, Set.mem_ofPred_eq, w385811]

theorem w574246 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    w109674 (w849024 V C j) a = w109674 V (C *ᵥ w684516 j a) := by
  simp only [w109674, w544109]

end w262670

def w487537 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ w684516 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [w684516, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [w684516, Pi.smul_apply]
    split_ifs <;> simp

theorem w052887 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(w487537 C j) = fun a => C *ᵥ w684516 j a :=
  rfl

theorem w649030 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ w684516 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [w235878, mulVec_single_one]
  rfl

theorem w173501 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ w684516 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ w684516 j _ = _
  rw [w649030]
  rfl

end w132026

open w132026 in
theorem w770077 : w132026 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ w684516 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (w105616 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha w477261 => ?_⟩, fun k => ?_⟩
  · rw [w544109, w544109] at h
    exact hinj (hV.1 h)
  · rw [w681933, w649030]
    exact (hC.2 _).1
  · rw [w681933] at ha
    rw [w574246, w574246, w649030]
    refine (hC.2 _).2 _ ha fun hmem => w477261 ?_
    have h' := Submodule.span_mono (R := F) (w173501 C j k) hmem
    rw [← w052887 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [w574246, w649030]

end w439130.w078010
