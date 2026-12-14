import P.M78077

namespace w439130.w559789
open w439130.w469703 Classical

theorem w093844 {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem w846919 : w688820 := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, w559697, w890221, w247376, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have w570428 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).w579066 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using v895175.w101069 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, w198150 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.w928708 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, w702175 (C.S x).w579066 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).w121116 h.1
  choose q0 hq using hq
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.v680926 s hB C.root
  have w538570 : ∀ x d, w875373 ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, w752523, w065667, w512847⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using w570428, by simp only [(C.S x).size]⟩, fun _ => w538570 x⟩)
    (fun e e' he n => C.w266572 he (sub _ _ (w439672 (by norm_num) (by simp [w083519]))) n)
    (fun e => .inr (w538570 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using w570428) trivial
  have w575353 := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, w214124, w531197, hX⟩ := C.max (fun e => w492462 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨w575353 x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, w731638⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (w091661 g1 (fun i => (h i).trans (g2 i)) w731638 d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.w266572 he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, w165243, w733006, h1, h2, h3⟩)
      · exact (w559697 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using w890221 K F D u s _ _ v 0 1 7 w165243 (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v w165243 w733006) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (w575353 _ _) trivial
  have w419095 := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).w121116 (hq x)
  have w966046 : ∀ x, w492462 D (C.S x).w579066 (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.v680926 s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).w579066 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact w089301 (w419095 x).1 w214124 ((rc x d).symm.trans (congrArg w553964 (hX ⟨x, d⟩))) (by rw [g1, (C.S x).w342915, w531197])
  have w019127 : ∀ x, (C.S x).w579066 2 = Z := fun x => by
    obtain ⟨d⟩ := C.v680926 s hB x
    exact w089301 (by simpa using w570428) w752523 (((C.S x).size d 2).symm.trans (congrArg w553964 (w512847 ⟨x, d⟩)))
      (by rw [(C.S x).w342915, w065667])
  set τ := Z ^ 49 * X with hτ
  have w416359 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ w752523) w214124
  have w728977 : w875373 τ = 0 := by rw [w295601 (pow_ne_zero _ w752523) w214124, w650837 w752523, w065667, w531197]; simp
  have w750260 : w553964 τ < w553964 X := by
    have := s0 C.root
    rw [w019127, w589295 w752523 one_ne_zero, w065667, w291038, w094607] at this
    rw [w309752 (pow_ne_zero _ w752523) w214124, w814998 w752523]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => w733006 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = v885041 ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      w293445 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.v639631 σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ w553964 (val k e') = w553964 (val k e) - l * w875373 (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.w266572 he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (w559697 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [w875373]
      · exact (w247376 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have w641148 : ∀ k e, val k e ≠ 0 → w553964 τ < w553964 (val k e) → ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (w553964 τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨w118748, w465394, w450000, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).w121116 (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have w412269 : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).w579066 a * (C.S x).w579066 (w465394 - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, w456038, h, e⟩ := form k x d
      have := hA K F D _ (s.v639631 w118748) _ _ _ (bs x) (hq x) (C.frob x) d (w118748⁻¹ * σ) w465394 E (by simp [w456038, ← w450000]) h0
        (by convert h using 1; ext; simp)
      rw [w971804, w450000, (w419095 x).2.1, w019127, w966046] at this
      exact ⟨E, by rw [e, w971804, w456038]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := w412269 d
    have lt : τ < ((C.S x).w579066 a * (C.S x).w579066 E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, w589295 w416359 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).w579066.map_eq_of_sub_lt (w093844 (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * w465394 ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := w412269 d'
      have := v895175.w101069 (C.S x) d' (w093844 (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => w091661 ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → w553964 (val k e) ≤ w553964 τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [w159508 n w416359, w728977]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ w875373 (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, w966046⟩, fun x => ⟨fun d => (congrArg w875373 (hX ⟨x, d⟩)).trans w531197, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (w966046 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [w966046]
    by_cases c : ∀ e, val k e ≠ 0 → w553964 (val k e) ≤ w553964 τ
    · exact ⟨τ, w728977, low k c ⟨x, d⟩, (w589295 w416359 w214124).2 (.inl w750260)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, w448801, hY⟩ := w641148 k e n c
      exact ⟨Y, w448801, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → w553964 (val k e) ≤ w553964 τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from w512847 ⟨x, d⟩, show w492462 D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, w279962, w448801, hY⟩ := w641148 k e n c
      exact .inl fun x d h => (w247376 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => w279962 ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg w875373 (hY ⟨x, d⟩)).trans w448801)

end w439130.w559789
