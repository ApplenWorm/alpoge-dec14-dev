import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w113691

open w902588
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def v248192 (s : ι → F) (l : ι → L) : F := ∑ i, w220534 Ω (l i) * s i

lemma w952185 (s : ι → F) (l l' : ι → L) : v248192 Ω s (l + l') = v248192 Ω s l + v248192 Ω s l' := by
  simp [v248192, w220534, add_mul, Finset.sum_add_distrib]

lemma w872667 (s : ι → F) (c : L) (l : ι → L) : v248192 Ω s (c • l) = w220534 Ω c * v248192 Ω s l := by
  simp [v248192, w220534, Finset.mul_sum, mul_assoc]

lemma w092956 (s : ι → F) (j : ι) : v248192 Ω s (Pi.single j (1 : L)) = s j := by
  simp [v248192, w220534, Pi.single_apply]

variable (L Ω) in
def w937069 (s : ι → F) (P : F → Prop) (h0 : P 0) (w081924 : ∀ a b, P a → P b → P (a + b))
    (w239453 : ∀ (c : L) a, P a → P (w220534 Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (v248192 Ω s l)}
  zero_mem' := by simpa [v248192, w220534] using h0
  add_mem' := fun {a b} ha hb => by
    show P (v248192 Ω s (a + b))
    rw [w952185]
    exact w081924 _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (v248192 Ω s (c • l))
    rw [w872667]
    exact w239453 c _ hl

lemma w048842 (s : ι → F) (P : F → Prop) (h0 : P 0) (w081924 : ∀ a b, P a → P b → P (a + b))
    (w239453 : ∀ (c : L) a, P a → P (w220534 Ω c * a)) (v : ι → L) (w573381 : ¬ P (v248192 Ω s v)) :
    w953472 L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := w937069 L Ω s P h0 w081924 w239453) (v := v) w573381
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ w937069 L Ω s P h0 w081924 w239453 from hP))

variable (L) in
lemma w064037 (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (v248192 Ω s l)) : w953472 L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma w727060 {s : ι → F} {p p' : F → Prop} (h : w953472 L Ω s p) (h' : w953472 L Ω s p') :
    w953472 L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, w512847, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [w512847, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma w452757 {s : ι → F} {p p' : F → Prop} (h : w953472 L Ω s p) (hp : ∀ q, p q → p' q) :
    w953472 L Ω s p' := by
  obtain ⟨Z, w512847, h⟩ := h
  exact ⟨Z, w512847, fun l hl => hp _ (h l hl)⟩

lemma w600634 {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, w953472 L Ω s (p V)) : w953472 L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact w064037 L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine w452757 (w727060 (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def w385857 (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma w947465 [Infinite L] (s : ι → F) (p : F → Prop) (h : w953472 L Ω s p) :
    ∃ l : ι → L, p (v248192 Ω s l) := by
  obtain ⟨Z, w512847, hp⟩ := h
  have htop : ⊤ ∉ Z.image (w385857 L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz w512847)
    have hmem : Pi.single j (1 : L) ∈ w385857 L z := he ▸ Submodule.mem_top
    exact hj (by simpa [w385857, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨w385857 L z, Finset.mem_image_of_mem _ hz, h0⟩

end w439130.w893729.v024315.w113691

namespace w439130.w893729.v024315

open w902588 w113691
open scoped Classical

theorem w960754 : w333951 := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => w947465 s p hp, fun hs 𝒱 w257393 => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have w713276 : w953472 L Ω s fun q => q ≠ 0 :=
    w048842 (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [w092956]; exact hj)
  refine w452757 (w727060 w713276 (w600634 s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (w220534 Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (w257393 V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : w953472 L Ω s fun q => ¬ V.valuation q < m :=
    w048842 s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [w092956, ← w802658]; exact lt_irrefl _)
  have hle : w953472 L Ω s fun q => V.valuation q ≤ m :=
    w064037 L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact w452757 (w727060 hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end w439130.w893729.v024315
