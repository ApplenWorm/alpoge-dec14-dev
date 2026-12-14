import P.M99343
import P.M74973

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w752792 {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (w (a / b)) = w875373 (w a) - w875373 (w b) := by
  have := w295601 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem w877134 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  obtain ⟨n, hn⟩ := w571666 w u
  rw [← hn, ← (w312799 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using w312799.1 hn (σ j)]; simp

theorem w796070 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ ∃ k l, w (v602622 D u (σ 0) (σ 1) 0) < w (v602622 D u k l 0) ∧
      w (v602622 D u (σ 2) (σ 3) 0) < w (v602622 D u k l 0) := by
  obtain ⟨n, hn⟩ := w571666 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (v602622 D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [w535065 hn, ← map_mul]; congr 1; unfold v602622; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [w877134]; rfl
  unfold o153732 f670928
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem w593884 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : v895175 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : o153732 D S.w579066 (u ∘ σ) < f670928 D S.w579066 u) : o153732 D (S.w d) (u ∘ σ) < f670928 D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (w796070 hu _ σ).1 h
  (w796070 hu _ σ).2 ⟨k, l, v895175.w101069 S d a, v895175.w101069 S d b⟩

theorem w479188 {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ w111896 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ w111896 200 L) (hb : b ∈ w111896 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | w277002
  · simp
  have := t _ (w169389 (inv_ne_zero w277002) (w624235 hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem w811939 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ w982453 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    o153732 D w (u ∘ σ) < f670928 D w u ↔ o153732 D w' (u ∘ σ) < f670928 D w' u := by
  have m := fun i j => w026877 (M := 200) (by norm_num) (w635760 (D := D) δ hu i j 0)
  simp only [w796070 hu, ← not_le, w479188 t (m _ _) (m _ _)]

theorem w784546 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    v885041 w (u ∘ σ) E ≤ max (v885041 w (u ∘ σ) (E - E')) (v885041 w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [w971804]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem w957148 [CharZero K] (S : v895175 2 K F D) : S.w579066 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.w579066 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using v895175.w101069 S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem w361507 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : w156162) {u : Fin 4 → F} (s : w897359 D u) (S : v895175 2 K F D) {q0 q}
    (b : ∃ t, w198150 S t) (h0 : w702175 S.w579066 S.δ0 q0) (h : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (ty : w830753 u S q ∅)
    (d : S.Dir) : w135607 D S.w579066 S.δ0 q0 u ∧ w135607 D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := w957148 S
  have w419095 := hS K F D u s _ _ _ s0 S.w121116 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have w942729 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      w293445 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, w875373 Y = 0 ∧ v885041 (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < w492462 D S.w579066 S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ w293445 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [w733006, dif_pos h', w971804, h'.choose_spec.1, ← w971804] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have w417174 : w492462 D (S.w d) (S.δ d) u = w492462 D S.w579066 S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.w579066 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact w089301 sd.1 w419095.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.w342915]))
  constructor <;> intro σ E w745764 <;> obtain ⟨τ, E', t0, i', Y, w448801, w223984, y2⟩ := form σ <;>
    refine (w784546 _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.v639631 σ) S _ _ b h0 h d τ E E' t0 w745764 i').trans_lt (by rw [w419095.2.1]; exact w942729 s0 w419095.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold v885041 at w223984 ⊢
    rw [← map_pow] at w223984 ⊢
    generalize (_ : F) ^ 7 = G at w223984 ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have w279962 : Y ≠ 0 := fun z => n (by simpa [z] using w223984)
    rw [w159508 (by simpa) w279962] at w223984 ⊢
    rw [S.size] at w223984
    exact w223984.imp_right fun c => ⟨c.1, by rw [w448801, S.w342915]⟩
  · exact (((hN K F D _ (s.v639631 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E w745764).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact w942729 (s2 d) sd.1)
  · exact w223984.trans_lt (w417174 ▸ y2)

theorem w415002 {S : v895175 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : w464291 S q B d) {a : F} (ha : a ∈ B) :
    w875373 (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [w875373]
  have := w752792 (w := S.w d) one_ne_zero n
  rw [map_one, w291038, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end w439130.w559789
