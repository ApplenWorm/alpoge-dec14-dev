module
public import P.M24525
public import P.M59774
import all P.M59774

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

section Size
variable {G : ℕ → ℕ} (hG : w767388 G) {i b g r m : ℕ}
include hG

private theorem w536597 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.v749740 (hG.v904578 hr hm)

private theorem w019383 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : w616086 r m ≤ G^[i + 3] b :=
  hG.v796781 (hG.v904578 (hG.v764192 (i := i) (by norm_num)) (w536597 hG hr hm))

private theorem w382752 (hm : m ≤ G^[i] b) : w172556 m ≤ G^[i + 4] b :=
  hG.v707039 (hG.v904578 (hG.v764192 (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.v764192 (i := i + 1) (x := 2) (by norm_num))

private theorem w118483 (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.v904578 (w462098 hG hg) (hG.up hm (by omega))

private theorem w168943 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    w737811 g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.v707039 (hG.v904578 (hG.v764192 (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.v764192 (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.v904578 (w118483 hG hg hm) (hG.up (w536597 hG hr hm) (by omega))
  exact hG.v707039 (hG.up h₃ (by omega)) hp

private theorem w313647 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * w737811 g r m ≤ G^[i + 7] b :=
  hG.v904578 (hG.v764192 (i := i + 4) (by norm_num)) (w168943 hG hg hr hm)

private theorem w665854 {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : w241677 g Γ r m) : w603778 t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.v764192 (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (w112956 hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.v764192 (i := i + 5) (by norm_num)
  · show w616086 r m ≤ G^[i + 7] b
    exact hG.up (w019383 hG hr hm) (by omega)
  · show 4 * w737811 g r m ≤ G^[i + 7] b
    exact w313647 hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (w118483 hG hg hm)
    fin_cases j
    · show w172556 m ≤ G^[i + 7] b
      exact hG.up (w382752 hG hm) (by omega)
    · show w172556 m + (e.1 + 1) * w616086 r m ≤ G^[i + 7] b
      exact hG.up (hG.v707039 (hG.up (w382752 hG hm) (by omega))
        (hG.v904578 he (hG.up (w019383 hG hr hm) (by omega)))) (by omega)
    · show w633834 g r m e.1 ≤ G^[i + 7] b
      exact hG.v796781 (hG.v796781 (w313647 hG hg hr hm))

private theorem w828564 {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (w241677 g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.w623132 (hG.v764192 (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.w623132 (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.w375862 (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.w623132 (w118483 hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.w375862 (hG.up h₃ (by omega)) (hG.w375862 hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.w311220 (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.w311220 (hG.w024953 (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.w311220 (hG.w623132 (hG.v764192 (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (w962455 g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.w311220 (w846311 hG hg) (hG.up h₂ (by omega))
  exact hG.w311220 (hG.up hA (by omega)) hB

end Size
theorem w863692 {G : ℕ → ℕ} (hG : w767388 G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (w380327 : Type) (_ : Fintype w380327) (wt : w380327 → ℕ) (w123263 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → w380327)
      (w778034 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → w380327) (w569330 : ∀ j, wt (inf j) = 40)
      (β : w609803 ⟨g, hg, Γ, base, w380327, wt, w123263, sec, w778034, inf, w569330⟩) (basis : w962455 g → w380327)
      (w028586 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        w119141.w026923 ⟨⟨g, hg, Γ, base, w380327, wt, w123263, sec, w778034, inf, w569330⟩, β, basis, w028586⟩ ∧
        w119141.w841495 ⟨⟨g, hg, Γ, base, w380327, wt, w123263, sec, w778034, inf, w569330⟩, β, basis, w028586⟩
          (G^[i + 30] b) := by
  classical
  let σ : v088177 := ⟨g, hg, Γ, base, w241677 g Γ r m, w603778, w218906, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : w609803 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := w737811 g r m
      eta := .inr (.inr (.inr (.inl ())))
      w755674 := by change w616086 r m + 1 = _; unfold w616086; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      w935412 := fun _ _ => rfl
      w610401 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      w043399 := fun _ => rfl
      w129921 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      w005716 := fun _ e => (w059782 e.2).2 }
  have aux : ∀ l, β.w776222 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : w119141.w841495 ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (w828564 hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (w665854 hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (w536597 hG hr hm') (by omega),
        hG.up (w168943 hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.w380327, σ.w655761, σ.wt, σ.w123263, σ.s, σ.w778034, σ.inf, σ.w569330, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (w059782 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end w439130.w250134
