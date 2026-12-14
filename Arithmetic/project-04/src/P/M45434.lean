import P.M40020

namespace w439130.w705092.Order

open Equiv

variable {d : ℕ}

private lemma w196855 (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma w615115 (i : Fin d) (g : v895175 d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, w196855, one_mul]

private lemma w420163 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private lemma w215962 : v333374 ([] : List (Fin d)) = 1 := rfl

private lemma w121886 (x : Fin d) (l : List (Fin d)) : v333374 (x :: l) = gen x * v333374 l := by
  simp [v333374]

private lemma w778200 (l l' : List (Fin d)) : v333374 (l ++ l') = v333374 l * v333374 l' := by
  simp [v333374]

private def w924947 (f : Fin d → v895175 d) (hf : ∀ i, f i * f i = 1) : v895175 d →* v895175 d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma w549016 (f : Fin d → v895175 d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    w924947 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma v849161 {φ ψ : v895175 d →* v895175 d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma w290512 (φ : MulAut (v895175 d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (v333374 l) = v333374 l := by
  induction l with
  | nil => simp [w215962]
  | cons x l ih =>
    rw [w121886, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma w645410 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def w914233 (a b i : Fin d) : v895175 d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def w402727 (a b i : Fin d) : v895175 d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma w655759 (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, w615115, w196855]

private lemma w960711 (a b i : Fin d) :
    w914233 a b i * w914233 a b i = 1 := by
  unfold w914233; split_ifs <;> simp only [w196855, w655759]

private lemma w545854 (a b i : Fin d) :
    w402727 a b i * w402727 a b i = 1 := by
  unfold w402727; split_ifs <;> simp only [w196855, w655759]

private lemma w988108 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma w936036 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma w805812 {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, w151472 a b φ := by
  have w713276 := w988108 hab
  let f := w924947 (w914233 a b) (w960711 a b)
  let g := w924947 (w402727 a b) (w545854 a b)
  have hf : ∀ i, f (gen i) = w914233 a b i := w549016 _ _
  have hg : ∀ i, g (gen i) = w402727 a b i := w549016 _ _
  have hgf : g.comp f = MonoidHom.id _ := v849161 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, w914233]
    split_ifs with h₁ h₂
    · simp [hg, w402727, w713276.symm, h₁]
    · simp [hg, w402727, w713276.symm, h₂, mul_assoc, w615115, w196855]
    · simp [hg, w402727, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := v849161 fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, w402727]
    split_ifs with h₁ h₂
    · simp [hf, w914233, w713276.symm, h₁, mul_assoc, w615115, w196855]
    · simp [hf, w914233, h₂]
    · simp [hf, w914233, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, w914233]
  · show f (gen b) = _
    simp [hf, w914233, w713276.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, w914233, h₁, h₂]

private lemma w183285 {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    v394181 P = v333374 (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * v333374 (l₂.filter (· ∈ P)))) := by
  rw [v394181, e, List.filter_append, w778200, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, w121886]

private lemma w029706 {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma w765734 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (v895175 d)}
    (hφ : w151472 a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (v394181 P) = v394181 (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := w645410 hab
  have hlt := w936036 hab
  have w229978 : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have w026792 : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (v333374 (l.filter (· ∈ Q))) = v333374 (l.filter (· ∈ Q)) := fun l hl Q =>
    w290512 φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have w118672 : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [w183285 e, w183285 e, map_mul, map_mul, map_mul, fix l₁ w229978,
    fix l₂ w026792, w118672 l₁ w229978, w118672 l₂ w026792]
  simp only [w029706, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, w615115]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma w698408 (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma w203121 {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma w646381 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w029706, Perm.mul_apply,
    w698408]
  refine and_congr_left fun hq => w203121 hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma w190466 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    v394181 ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * v394181 (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := w645410 hab
  have hlt := w936036 hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [w183285 e, w183285 e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w029706, Perm.mul_apply,
    w698408, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, w215962, one_mul, one_mul]

private lemma w563710 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (v895175 d)}
    (hφ : w151472 a b φ) {π : Perm (Fin d)} {ψ : MulAut (v895175 d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : w076961 π ψ) : w076961 (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, w765734 hab hφ _ hS]
  by_cases hp : π p = b
  · rw [w190466 hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      w420163]
    simp only [mul_assoc]
  · rw [w646381 hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem w335924 : w627488 := fun _ _ _ =>
  ⟨w805812, fun _ hφ => ⟨w765734 hφ.1 hφ, fun _ _ hπ hψ => w563710 hφ.1 hφ hπ hψ⟩⟩

end w439130.w705092.Order
