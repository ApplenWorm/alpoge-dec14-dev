import P.M00384
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem w563696 {a : w901829 g} (ha : a.v014755) {f : w541248 g → w541248 g'} (hf : AnalyticOnNhd ℂ f (w624951 g))
    (hm : Set.MapsTo f (w624951 g) (w624951 g')) : (a.map f).v014755 :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem w973244 {k : ℕ} {a b : w901829 g} (h : w175802 v393366 k a b) {f : w541248 g → w541248 g'} (hf : AnalyticOnNhd ℂ f (w624951 g))
    (hm : Set.MapsTo f (w624951 g) (w624951 g')) : w175802 v393366 k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨w563696 h1 hf hm, w563696 h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem w179465 {a b : w901829 g} (ha : a.v014755) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    v393366 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem v157470 : w338331 := by
  intro w367541 w030712 w411932 w158765 w180622 g k a ha
  obtain ⟨C, -, hE⟩ := w180622 g
  have hs : ∀ b : w901829 g, b.v014755 → sym (b.β b.c) ∈ w499241 g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : w901829 g, v393366 b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have w911673 : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have w376869 := w158765 g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at w376869
    have w004267 := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ w376869).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => w179465 ha, fun G _ ρ A m γ hA ⟨L, hL, w569935, hγ⟩ => ?_⟩
  · have key : b.v014755 ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨w563696 ha hf hm, w973244 hb hf hm⟩⟩
  have han : ∀ δ : w467740 g, AnalyticOnNhd ℂ (w177209 δ) (w624951 g) := fun δ => ((w030712 g).2.2 δ).1
  have hmp : ∀ δ : w467740 g, Set.MapsTo (w177209 δ) (w624951 g) (w624951 g) := fun δ v w573381 => ((w367541 g).2.2.2 δ v w573381).2.1
  have one : ∀ b b' : w901829 g, v393366 b b' → w175802 v393366 1 b b' := fun b b' => (w411932 _ _ v393366 (v393366 (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : w901829 g), w175802 v393366 i b b' → w175802 v393366 j b' b'' → w175802 v393366 (i + j) b b'' :=
    fun i j b b' b'' => (w411932 _ _ v393366 (v393366 (g := g)) i j b b' b'').2.1
  have key : w175802 v393366 (L.length * (k + 1) + 1) a (a.map (w177209 (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (w179465 ha rfl rfl fun t ht => ((w367541 g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := w973244 (ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : v393366 ((a.map (w177209 (ρ L.prod))).map (w177209 (ρ δ))) (a.map (w177209 (ρ δ * ρ L.prod))) :=
        w179465 (w563696 (w563696 ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((w367541 g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (w569935 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (w411932 _ _ v393366 (v393366 (g := g)) _ _ a _ a).1 (by gcongr)
    (w179465 (w563696 ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end w810138.w527224
