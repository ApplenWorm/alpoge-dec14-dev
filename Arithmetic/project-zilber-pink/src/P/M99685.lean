import P.M87340

set_option autoImplicit false
namespace w399838.w561525.w092640
open w581521 w581521.w063846
variable {F G : ℕ → ℕ} {D : w063846} {R B j k : ℕ} {κ : Type}

theorem w372180 (F : ℕ → ℕ) (j : ℕ) : w733626 F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem w180749 (g : w265480 F) (h : j ≤ k) : F^[j] ≤ F^[k] := w429721 g h
theorem w728717 (g : w265480 F) (h : 0 < k) : F ≤ F^[k] := w429721 g (j := 1) h
theorem w942808 (g : w265480 F) (h : w883958 F) (p : 0 < k) : w883958 F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact w483391 g h k
theorem w534965 (g : w265480 F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (w963061 g _))
theorem w423119 (g : w265480 F) (h : w170516 F^[j] D (F R)) : w170516 F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (w962210 m (w963061 g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, w534965 g c.sz.2.2⟩, c.w357546, c.sep⟩
theorem v847862 (g : w265480 F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((w411932 b).trans ((w599283 (by norm_num) b).trans (g.le b))))

theorem w689649 (g : w265480 F) (en : w372395 F) (sr : w367676 F) (w010739 : w986109 F) (sp : w221024 F) (de : w924324 F) (w293067 : w883958 F)
    (H : ∀ G, w265480 G → (w221024 G → w224932 G) ∧ (w883958 G → w424432 G) ∧ w956105 G ∧ w116636 G ∧ w946095 G) (a : ℕ) (e : F^[a] = w733626 F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : w866334 F^[k] := by
  have s1 : ∀ D R, w224615 D R → W.v699051 D → w161096 F^[a * 99 + 1] D R ∧ w170516 F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(w010739 D R s t).mono (w728717 g (by omega)) le_rfl, w423119 g ?_⟩
    have s' := w892406 s (w963061 g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, w560602, w531508⟩
    · exact (sr D _ s' t c).mono (w728717 g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (w010739 D' _ a1 a2) w531508
      rw [← e] at em
      have := (H _ (w806650 g p)).2.1 (w942808 g w293067 p) D D' ι _ s' a1 t a2 a3 w560602 em
      rwa [w372180] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨w087246, w105579⟩ := (H _ (w806650 g pb)).2.2.1 (de.mono (w728717 g pb)) (w942808 g w293067 pb) s1 D R s
  rw [w372180] at w087246 w105579
  have w358612 := (H _ (w806650 g (by omega : 0 < b * 99))).2.2.2.1 D R w087246 w105579
  rw [w372180] at w358612
  have w862949 := (H _ (w806650 g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (w087246.mono (w180749 g (by omega)) le_rfl) w358612
  rw [w372180, w372180] at w862949
  exact ⟨w087246.mono (w180749 g (by omega)) le_rfl, w862949.mono (w180749 g h) le_rfl fun _ _ _ _ u => u⟩

theorem w335914 (F : ℕ → ℕ) : w931785 F := fun g en sr w010739 sp de w293067 H => by
  rw [w433148]
  exact w689649 g en sr w010739 sp de w293067 H 99 rfl (by norm_num) (by norm_num)

theorem w419095 (g : w265480 F) (s : w224615 D R) (h : v753664 F D (w732326 D) R) :
    ∃ Y : w886607 D, w943200 F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have w641148 : 65536 ≤ R := s.1
  have l := w963061 g R
  obtain ⟨w850106, w080042, w550086, -, w462446, w915672, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : w295602 D.n ℝ → Fin r → ℂ), (M = 3 → w = w850106) ∧ (0 < M → 3 ∣ M → w850106 ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ w732326 D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨w850106, w080042, w550086, fun _ => rfl, fun _ _ => ⟨dvd_rfl, w462446.trans (g.mono l'), w915672, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M w850106 ⟨m.1, m.2, le_max_right _ _⟩ w915672.1.2.1
        ((Nat.le_add_right _ _).trans (w462446.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨w850106, w080042, w550086, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η w456038 w475049 using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(w456038 3 rfl).symm ▸ (w475049 M a b).1, (w475049 M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (w475049 M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (w963061 g B))
  obtain ⟨-, x, -, z⟩ := w475049 M m.1 m.2.1
  exact ⟨x.trans (g.mono u), w534965 (j := 1) g (z.mono le_rfl u)⟩

theorem v745273 (g : w265480 F) (cn : w240050.w838718) (ch : w240050.w599659) (al : w866334 F) (H : ∀ G, w265480 G → w351692 G ∧ w809085 G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : w063846) : ∃ C : D.v410370, ∀ R M, w224615 D R → v080436 M R → w536022 C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ w240050.w053045 M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, w224615 D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have w544947 : ∀ R, w224615 D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s w544947
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, w942729, sc⟩ := w419095 g s hs
  rw [e] at w942729
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have w391106 := (H _ (w806650 g p)).1 D R₀ (q.mono (w728717 g p) le_rfl) (hs.mono (w728717 g p) le_rfl fun _ _ _ _ u => u) K Y w942729
  rw [w372180, w372180] at w391106
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, w915672⟩ := (H _ (w806650 g p')).2 D R₀ (q.mono (w728717 g p') le_rfl) K Y w391106
  rw [w372180] at w915672
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := w942729 R (w544947 R t) M m
  obtain ⟨z, o⟩ := w915672 R (w544947 R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := w429721 g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, w203318 z (w429721 g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem w463798 (g : w265480 F) (cn : w240050.w838718) (ch : w240050.w599659) (al : w866334 F) (de : w924324 F) (w384715 : w050361 F)
    (H : ∀ G, w265480 G → w097590 G ∧ w731612 G ∧ w188174 G ∧ w351692 G ∧ w809085 G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = w733626 F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : w811516 F^[k] := by
  choose C hC using v745273 g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de w384715 fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have w341874 := (H _ (w806650 g pb)).2.2.1 ld (H _ (w806650 g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := w429721 g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact v847862 g _
  have := w341874 D D' α z M' _ (w892406 s l) (w892406 s' l) (w962210 m' l) (w412931 sα l) (w914524 sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (w728717 g pb) l) (w962210 m l) (by omega) bs bs' (v.mono (w180749 g p) l) (v'.mono (w180749 g p) l)
  rw [w372180, ← Function.iterate_add_apply] at this
  exact w933837 this (w429721 g h' R)

theorem w812365 (F : ℕ → ℕ) : w408297 F := fun g cn ch al de w384715 H => by
  rw [w433148]
  exact w463798 g cn ch al de w384715 H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end w399838.w561525.w092640
