import P.M96107

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w845403 {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem w897359.v715385 {u : Fin 4 → F} (s : w897359 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem w959239 {u : Fin 4 → F} (s : w897359 D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < n746359 w u) :
    (w (u 0) = n746359 w u ∧ w (u 1) = n746359 w u) ∨
      (w (u 0) < n746359 w u ∧ w (u 1) < n746359 w u ∧ w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u) := by
  obtain ⟨n, hn⟩ := w571666 w u
  have le := fun i => (w312799.1 hn i).trans_eq hn
  by_cases a : w (u 0) = n746359 w u
  · exact .inl ⟨a, (w845403 (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = n746359 w u
  · exact absurd ((w845403 (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.v715385, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (w845403 (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(w845403 (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def w634662 (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem w634662.v791575 {v : Fin 4 → F} (s : w897359 D v) {w : Valuation F Γ} (h : w634662 w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = n746359 w v := by
  have e : w (v 2) = w (v 3) := w845403 (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.v715385, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, w312799.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem w233747 [IsAlgClosed K] [CharZero K] (hA : w833231) (hB : w876747) (hC : w914093) (hD : w294410) (hL : Loc)
    {v : Fin 4 → F} (s : w897359 D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : v090508 2 w δ)
    (fr : w702175 w δ q) (r : ∀ k, w448512 D w δ q v k ↔ k = 0 ∨ k = 1) :
    (w634662 w v → (w (v602622 D v 0 1 3) * w (v602622 D v 1 3 3)) ^ 7 = w492462 D w δ v ∧ w (v602622 D v 0 3 3) = w (v602622 D v 1 3 3)) ∧
    (¬ w634662 w v → w (v 0) = n746359 w v ∧ w (v 1) = n746359 w v ∧
      (w (v 2) = n746359 w v → w (v 3) = n746359 w v → w (v407895 D (v 0 / v 1)) < w (v407895 D (v 0 / v 3)))) := by
  have w419095 := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have w074350 := (o.v791575 s).2
    have a := hA hL K F D v s w δ q h2 ap fr (w074350 ▸ o.1) (w074350 ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.v639631 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [w877134, ← w074350]; exact o.2)
      (by rw [w877134, ← w074350]; exact o.1) ((w191452 _ (w419095.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [w216426, w216426, w419095.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [w593808 w s.ne 1 0] at b
    simp only [w535065 w074350] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => w419095.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < f670928 D w v → (w (v a) = n746359 w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = n746359 w v ∨ w (v c) = n746359 w v ∧ w (v d) = n746359 w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : o153732 D w (v ∘ τ) < f670928 D w (v ∘ τ) := by rwa [w627610, o153732, w216426, w216426]
    have p := w959239 (s.v639631 τ) (hD K F D _ (s.v639631 τ) w z').1
    rw [w877134] at p
    exact ⟨fun n c => (r _).1 ((w191452 τ (w419095.2.1 τ) 1).1 (hB hL K F D _ (s.v639631 τ) w δ q h2 ap fr z'
      (by rwa [w877134]) ((w191452 τ (w419095.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : w381277 D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [w694462, o153732, w216426, w216426] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases w959239 s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨w456038, w475049 | w475049⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (w456038 w475049 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 w475049.1 (.inr rfl)) (by decide)
  · obtain ⟨w456038, w475049 | w475049⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (w456038 w475049 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, w593808 w s.ne 1 2]; exact z)).1 w475049.2 (.inr rfl))
        (by decide)

theorem v895175.w595864 (S : v895175 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact w089301 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.w342915])

theorem w756910 [CharZero K] (S : v895175 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.w579066 η < 1) : S.w579066 η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.w579066 η = 1 := le_antisymm (by simpa using v895175.w758913 S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have w942729 : ∀ g, S.w579066 g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact v895175.w101069 S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (w942729 _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using v895175.w101069 S d (g := 2) (h := η) (e0 ▸ (w957148 S).1))
  have w087246 : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((w957148 S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, w087246, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using w942729 _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.w579066 (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (w942729 _ k) t using 2
    rw [eq]; ring
  · have w456038 : 1 ≤ S.w d (algebraMap K F (1 - c)) := v895175.w595864 S d _ ▸ not_lt.1 k
    refine (s1.le.trans w456038).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ w456038
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end w439130.w559789
