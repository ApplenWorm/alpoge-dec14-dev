import P.M79556

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev w926895 (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev v297605 (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (w926895 b f, v297605 b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (v510590 k S)) (l : j ≤ k := by omega) : Z (v510590 j S) := fun u a => z u (w419881.up a l)
theorem Z.w225675 {k : ℕ} (z : Z (v510590 k S)) {f} (p : f ∈ v288669 d (v510590 k S)) (o : f ≠ 0) : ∃ g ∈ v288669 d (v510590 (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, v288669.v888293 (v288669.up p) (w419881.v308409 (p.2 f.natDegree)), z.v730958 p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.v308409 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem v625252 {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem v288669.v957260 {f : (K × K')[X]} (p : f ∈ v288669 d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem v485831 (b : K) (e : ℕ) : ∀ k, ∀ h ∈ v288669 d (v510590 k S), h ≠ 0 → h.degree < e → w926895 b h = 0 → Z (v510590 (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' v288669 d (v510590 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ v288669 d (v510590 (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ w926895 b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.w225675 p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ v288669 d (v510590 j S), f.degree < g.degree → w926895 b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, v288669.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : v297605 b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (v625252 m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have w012213 : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ v288669 d (v510590 j S), u.degree < n →
        u.degree < g.degree → v297605 b' u = 0 → w926895 b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j w271445 w630743 u p' l1 w079641 s
        rw [mul_add_one] at w630743
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.w225675 p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, w087246, x, x1, f, w166225⟩ := v288669.v964276 m' _ _ g p' (v288669.up p) (v288669.v957260 p)
        have x0 := t _ (by omega) (by omega) x x1 ((w166225.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((w166225.trans_le l').trans w079641) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q w087246 ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, w166225⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (v625252 m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((w166225.trans_le l').trans w079641).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, w166225⟩ := v288669.v964276 m _ _ f p (v288669.up p') (v288669.v957260 p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c w012213
    exact ⟨fun s => by rw [c _ (by omega) x x1 w166225 s, map_zero], w012213 d _ (by omega) (by omega) x x1
      (w166225.trans_le (degree_le_of_natDegree_le p.1)) w166225⟩
theorem w317628 (f : S.Finite) (z : Z (v510590 (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' v288669 d (v510590 0 S)) := by
  by_cases c : ∃ h ∈ v288669 d (v510590 0 S), h ≠ 0 ∧ w926895 b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact v485831 b _ 0 h p o (v288669.v957260 p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((v288669.fin (d := d) (w199528 (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.w225675 p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem w647967 : w287700 fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem w340283 : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((w042049 _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((w341392 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (v799560 (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (w317628 (d := d) (w199528 (k := 2) f) (fun u a => h u (up (w799273 subset_rfl a) l) 0 v130047) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, v288669.mono (v288669.v121055 a a') (fun _ => v929462) le_rfl, rfl⟩
end w399838.w419881
