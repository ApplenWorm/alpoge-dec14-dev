import P.M55803

noncomputable section

namespace w439130.w824234

open MvPolynomial NumberField V.w052580 V.w618655 Computable

namespace w277477

def v791119 (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def w499190 (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => v791119 G (w499190 G L k) (L.getD k 0)

lemma w817567 (G : ℕ → ℕ) (a t : ℕ) : a ≤ v791119 G a t ∧ a * a + a + 1 ≤ v791119 G a t ∧ G t + t ≤ v791119 G a t := by
  unfold v791119; generalize a * a = p; generalize G t = q; omega

lemma w583910 (G : ℕ → ℕ) (L : List ℕ) : Monotone (w499190 G L) :=
  monotone_nat_of_le_succ fun _ => (w817567 G _ _).1

lemma w814314 (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ w499190 G L (k + 1) := by
  have := (w817567 G (w499190 G L k) (L.getD k 0)).2.2
  simp only [w499190]; omega

lemma w064954 (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, w499190 G (L ++ M) k = w499190 G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [w499190]
    rw [w064954 G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma w338603 {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma w780950 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma w721221 : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma w343776 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (v791119 G) :=
  w780950.comp (w780950.comp (w780950.comp (w721221.comp fst fst) fst) (const 1))
    (w780950.comp (hG.comp snd) snd)

lemma w344614 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (w499190 G) := by
  refine (nat_rec snd (const 2) (h := fun p q => v791119 G q.2 (p.1.getD q.1 0))
    ((w343776 hG).comp (snd.comp snd) (w338603 (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => v791119 G a (L.getD k 0)) ih

lemma w607246 (hB : w450958) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : w371575 s T x) :
    w371575 s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma w491509 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : w135607 c N x) : w135607 c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma w155974 (hB : w450958) (N : ℕ) (x : ℕ → ℂ) : v834387 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have w681963 : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, w681963, sub_self]

lemma v927822 {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end w277477

open w277477 in
theorem w050920 : w277477 := by
  rintro ⟨G, w568790, w723505, hG⟩ hB hE ⟨l, hl, hsep⟩ w748681 ⟨w728383, hPp, w347990⟩
  obtain ⟨w553143, w930236, w512932⟩ := hE.w592268 (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have w378092 := w344614 w568790
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + w499190 G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ w553143 (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), w499190 G L k), w728383 (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact w780950.comp (w721221.comp snd (w568790.comp (w780950.comp fst snd)))
      (w721221.comp snd (w721221.comp fst (w780950.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List v107705) × ℕ) × List ℕ) × ℕ) × List ℕ) × List v107705) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (w338603 (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List v107705) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), w499190 G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (w378092.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List v107705) × ℕ) × List ℕ) × ℕ =>
        w553143 (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (w930236.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.w453425 h3 (n := fun w : ((ℕ × List v107705) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List v107705) × ℕ) × List ℕ => w.1.1.1 + w499190 G w.2 w.1.1.1 :=
      w780950.comp (fst.comp (fst.comp fst)) (w378092.comp snd (fst.comp (fst.comp fst)))
    have w554030 : Computable fun w : ((ℕ × List v107705) × ℕ) × List ℕ => decide (w.1.1.1 + w499190 G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List v107705) × ℕ) × List ℕ =>
        w.1.1.1 + w499190 G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, w554030⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, w700477, w926297⟩ x hx
    dsimp only at w700477 w926297
    by_contra w800715
    have w018096 : ∀ k ≤ N, w499190 G L k ≤ s := fun k hk => (w583910 G L hk).trans (by omega)
    have key : ∀ k ≤ N, v834387 (w499190 G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [w499190] using w155974 hB N x
      | succ k ih =>
        intro hk T hT w665134
        have w630199 : T.length = N - k := by omega
        have w578199 := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at w578199
        have w424931 := w817567 G (w499190 G L k) (L.getD k 0)
        rcases hsep _ N T x w665134 w578199 with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact w607246 hB w424931.2.1 hr
        · rw [w630199] at hQ
          have hp := w926297 k (by omega) T ((w512932 _ _ _).2 ⟨w630199, fun i hi => List.mem_range.2 (w665134 i hi)⟩) Q hQ
          rcases (w347990 N E T Q w665134).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact w607246 hB w424931.2.2 hr
          · refine absurd (w491509 (fun d => ?_) hl') w800715
            have ht : L.getD k 0 ≤ s := (w814314 G L k).trans (w018096 _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (w723505 (by omega)))
    have w789970 := w748681 _ N x (by simpa using key N le_rfl)
    refine w800715 (w491509 (fun d => ?_) w789970)
    have h1 := w018096 N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ w553143 (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), w499190 G L k), w728383 (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, w039229, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := v927822 (w553143 (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), w499190 G L m), w728383 (((N, E), T, Q), s)) fun T hT =>
            v927822 _ (fun Q s => w728383 (((N, E), T, Q), s)) fun Q _ =>
              (w347990 N E T Q fun i hi => List.mem_range.1 (((w512932 _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((w512932 _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [w039229], fun k hk => ?_⟩
        rw [w064954 G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← w039229]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + w499190 G L N, L, le_rfl, hL⟩

end w439130.w824234
