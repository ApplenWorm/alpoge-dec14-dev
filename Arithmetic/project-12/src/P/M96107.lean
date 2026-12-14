import P.M14349
import P.M73788

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w682221 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : w875373 (v (u n)) = w875373 (n746359 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g))
    (f : ∀ i, v121985 v u i = 0 ∨ 7 ≤ v121985 v u i) (n0 : v602622 D u i j n ≠ 0) :
    v121985 v u i + v121985 v u j - 7 ≤ w875373 (v (v602622 D u i j n)) := by
  have w012489 : v407895 D (u i / u j) ≠ 0 := fun z => n0 (by simp [v602622, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => w012489 (by simp [v407895, z])
  have w575353 := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → w875373 (v (a * b)) = w875373 (v a) + w875373 (v b) := fun a b ha hb => by
    rw [map_mul, w295601 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → w875373 (v (a ^ k)) = k * w875373 (v a) := fun a k ha => by
    rw [map_pow, w650837 (by simpa)]
  have a1 := M _ _ w575353 (hu j)
  have a2 := M _ _ w012489 w575353
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show v407895 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ w575353] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, w291038] at a3
  have := h1 _ d0; have w379032 := f i; have fj := f j
  unfold v121985 at w379032 fj ⊢
  rw [v602622, M _ _ (by simp [hu]) (by simp [hu, w012489]), M _ _ (hu i) (by simp [hu, w012489]), M _ _ (hu j) (by simp [w012489]),
    P _ _ (inv_ne_zero (hu n)), P _ _ w012489]
  push_cast; omega

theorem w448761 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : v929462 u ⊆ B) (C : w280684 D B fun δ q => w606219 D δ q u) (sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, v121985 ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ v121985 ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = n746359 ((C.S e.1).w e.2) u → v602622 D u i j n ≠ 0 →
        0 ≤ w875373 ((C.S e.1).w e.2 (v602622 D u i j n)) ∧
        v121985 ((C.S e.1).w e.2) u i + v121985 ((C.S e.1).w e.2) u j - 7 ≤ w875373 ((C.S e.1).w e.2 (v602622 D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, w165243, w733006, h1, -, h3⟩)
  · have o : ∀ i, v121985 ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := w571666 ((C.S e.1).w e.2) u
      rw [v121985, ← hn, w415002 h (hB (.inl ⟨i, rfl⟩)), w415002 h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : v407895 D (u i / u j) ∈ R := by
      rw [v407895, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ w875373 ((C.S e.1).w e.2 (v602622 D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := v323729 hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v w165243 w733006 i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [v121985, v121985, hn] at this
    rw [o, o, (h3 _ (sub _ _ (w026877 (by norm_num) (w635760 _ hu i j n)))).1]
    exact ⟨w047021 hu (by omega) h1 (f v w165243 w733006) n0, w682221 hu (by omega) h1 (f v w165243 w733006) n0⟩

theorem w721188 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : v895175 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = n746359 (S.w d) u) : ¬ w492574 u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, w553964 (S.w d (u n)) = w553964 (S.w d (u i)) ∧ w875373 (S.w d (u i)) ≤ w875373 (S.w d (u n)) := fun d => by
    have := (w159508 (by simp [hu]) (by simp [hu])).1 (w312799.1 (h d) n)
    have e : S.w579066 (u n) = S.w579066 (u i) := le_antisymm (v895175.w758913 S d (w312799.1 (h d) n)) (w312799.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := w091661 (S.fin (u n / u i)) (fun d => by rw [w752792 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [w752792 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), w089301 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact w312799.1 (h d) j
  exact mv c hc

theorem w368378 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : w156162) {u : Fin 4 → F} (s : w897359 D u)
    (S : v895175 2 K F D) {q0 q I} (b : ∃ t, w198150 S t) (h0 : w702175 S.w579066 S.δ0 q0) (h : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (ty : w830753 u S q I) (d : S.Dir) (k : Fin 4) :
    (w448512 D S.w579066 S.δ0 q0 u k ↔ k ∈ I) ∧ (w448512 D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := w957148 S
  have w419095 := hS K F D u s _ _ _ s0 S.w121116 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have w942729 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have w531197 : w875373 (w492462 D S.w579066 S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.w579066 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.w342915]
  have w417174 := w089301 sd.1 w419095.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans w531197.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ w293445 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [w733006, dif_pos h'] at t
  obtain ⟨w456038, w674330⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t w456038 w674330
  generalize h'.choose.2 = G at t w674330
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ w293445 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, v885041 w (u ∘ σ) G = v885041 w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [w456038, ← c], by convert w674330 using 1; ext; simp, fun w => by rw [w971804, w971804, c, w456038]⟩
  have w118672 : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, v885041 w (u ∘ σ) (E - G) < X →
      (v885041 w (u ∘ σ) E = X ↔ v885041 w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [w971804] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact w093844 lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (w093844 lt)]
  have id : v885041 (S.w d) (u ∘ ρ) G = w492462 D S.w579066 S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, w223984, y2⟩ := t.2 n; exact (w223984.trans_lt y2).ne c, t.1⟩
  have i0 : v885041 S.w579066 (u ∘ ρ) G = w492462 D S.w579066 S.δ0 u ↔ k ∈ I := by
    unfold v885041 at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, w448801, w223984, y2⟩ := t.2 n
      have w586492 : G ≠ 0 := fun z => w419095.1 (by simp [← c, z])
      have w279962 : Y ≠ 0 := fun z => w586492 (by simpa [z] using w223984)
      rw [w159508 (by simpa) w279962, S.size, c] at w223984
      rw [w589295 w279962 w419095.1, w531197, w448801] at y2
      rcases w223984 with w223984 | w223984 <;> rcases y2 with y2 | y2 <;> first | linarith [w223984.1] | linarith | exact y2.2.false
    · have w586492 : G ≠ 0 := fun z => w419095.1 (by simp [← t.1 c, z])
      exact w089301 (by simpa) w419095.1 (by rw [← t.1 c, S.size]) (by rw [w531197, S.w342915])
  have a0 := fun σ c E w680519 => w118672 S.w579066 σ E _ ((hA K F D _ (s.v639631 σ) S _ _ b h0 h d _ E G (mv σ c).1 w680519
    (mv σ c).2.1).trans_lt (by rw [w419095.2.1]; exact w942729 s0 w419095.1))
  refine ⟨⟨fun ⟨σ, E, c, w680519, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E w680519).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, w680519, r⟩ => id.1 ?_, fun c => ⟨ρ, G, w456038, w674330, w417174 ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, w680519⟩ := (hN K F D u s _ _ _ s0 S.w121116 h0).1 k
    exact ⟨σ, E, c0, w680519, (a0 σ c0 E w680519).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← w417174, ← (mv σ c).2.2]
    exact (w118672 _ σ E _ ((((hN K F D _ (s.v639631 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E w680519).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact w942729 (s2 d) sd.1))).1 r

theorem w191452 {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : w492462 D w δ (u ∘ τ) = w492462 D w δ u) (k : Fin 4) : w448512 D w δ q (u ∘ τ) k ↔ w448512 D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem w216426 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [w877134]; rfl
theorem w627610 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u :=
  le_antisymm (Finset.sup_le fun c _ => (w216426 w u σ _ _).trans_le (w848307 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [w216426] using w848307 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem w829665 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = D a / a - D b / b := by
  rw [v407895, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem w593808 (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w829665 (hu i) (hu j), w829665 (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end w439130.w559789
