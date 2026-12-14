import P.M36306
import P.M65830
import P.M14735

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.H.w068517
open MvPolynomial w810138.w250134.w036596 w581521.H.w933133 w581521.H.w638885 w581521.w063846
open w810138.w250134 hiding w497977
open w810138.F (v343061)
attribute [local irreducible] w399838.A w299695.E
open w399838.w293061 (v921748)
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem w699911 (hm : w273445) (w814753 : w399838.w293061.w435170) (hz : w182391 C ζ) (m : ℕ) (G : w141995 (Option (Option (Fin (C.r 3))))) {Z : ℕ} (w774495 : w299695.w524132 Z)
    (l1 : G.n ≤ Z) (w079641 : G.M ≤ Z) (w166225 : m ≤ Z) (w285968 : C.r 3 ≤ Z) (int : ∀ i, w399838.w293061.w943200 G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = w872534 C ζ c₀ x o) : ∀ Y (Λ : Σ l, w046264 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ w299695.E 1 (w299695.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : w377109 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = w872534 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← w214489, e, map_zero]
  obtain ⟨q, hq, eq⟩ := w399838.w293061.w208724 w774495 ((Fintype.card_fin _).trans_le w285968) fun c => int (some (some c))
  replace w814753 := w814753 G.n Z w774495 l1
  have w747348 : w299695.E 1 Z ≤ w299695.E 2 Z := w299695.up le_rfl
  have w583709 : G.n ^ G.n + (m + 2) ≤ w299695.E 1 Z := w399838.w293061.v357555 w774495
  have w462446 := w299695.w633640 1 Z
  replace w774495 := w774495.E 2
  generalize w299695.E 2 Z = c2 at w814753 w747348 w774495 ⊢
  generalize w299695.E 1 Z = c1 at hq w747348 w583709 w462446
  have y := ((v921748.v011996 (X := c2)).add (v921748.const c1)).add (v921748.const G.M)
  have he := ((v921748.const (X := c2) G.M).add ((v921748.v011996.mul v921748.v011996).mul ((((v921748.const (X := c2) (m + 2)).add (y.w022064.w022064.add (v921748.const 1))).add
    ((((((v921748.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex w774495
  clear w747348 w583709 w462446 l1 w079641 w166225 w285968
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := w560058 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := w245160 G.bas (Y := Y + c1 + G.M) (w259692 hq' (by omega)) (w259692 hq (by omega)) G.pos
    (w579304 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(w357067.v910903 i).mono (by omega) (w755410 _), w176578 _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ w022064 Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have w972854 : ∀ a, V a ∈ w377109 G.x := fun a => w090558 (pow_pos G.pos (w022064 Y')) (w727165 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : w377109 G.x →+* ℂ) a b, val φ (G.M ^ w022064 Y' * (V a - V b)) = G.M ^ w022064 Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [v939105 φ (pow_mem (natCast_mem _ _) _) (sub_mem (w972854 a) (w972854 b)), v855644 φ (natCast_mem _ _), v009364,
      v701206 φ (w972854 a) (w972854 b)]
  have sp := fun x a b => spec (x := x) (A := w377109 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (w022064 (w022064 Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (w455416 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ w022064 Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : w455416 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (w814753 G.K G.x (Fin m) (fun a => G.M ^ w022064 Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => w663026 ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((w126904 G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have w072722 : ∀ (φ : w377109 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← w921950 φ G.w564880, e, v767216]
    obtain ⟨s, hs⟩ := w971975 hz.1 (b := val φ (G.ξ (some none))) (by
      have := w072722 φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [w214489, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((w241358 φ s.toRingHom _).trans hs) (w072722 _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.w564880 _) w972854 c
    by_contra! z
    refine ne (g.1.injective (w886124 Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [w241358, w241358, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 w570428 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), w579304 (w954770 Nat.lt_two_pow_self.le (w572199 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.w564880 _) w972854 c
  have w338154 := w709757 (dvd_mul_right _ _) u
  have w958869 : ∀ y : w455416 G.x, val φ y ∈ O := fun y => w034976.1 (w606148 φ (w113124 _) (w727165 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.w455305 i
    refine w616424 w338154 ?_
    rw [← v009364 φ, ← v939105 φ (natCast_mem _ _) (w113124 _ i), ← hf]
    exact (w921950 φ G.w564880 f).symm ▸ w713358 O d f
  let ψ : w455416 G.x →+* O := (φ.comp (Subring.inclusion fun _ => w727165)).codRestrict O fun y => w273828 φ (w727165 y.2) ▸ w958869 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [w273828 φ (w727165 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (w570428 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, w338154, one_pow, one_mul, hg, hg]
    simpa [w046264.w731930] using h i))
  rw [SubringClass.coe_natCast, v009364] at this
  exact this.ne (w709757 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem w483734 : w399838.w293061.w167715 := by
  intro w986238 _ w938749 w814753 eqn hm D C ζ hz m R w684624 w566685 l Y Λ hY x a c₀ b
  classical
  have w774495 : w299695.w524132 R := w684624.1
  have w059037 := w684624.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ w299695.E 1 (w299695.E 2 (w299695.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, v343061 (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, v343061 (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, v343061 (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, w617143, w020316, -, g⟩ := w938749 _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, v343061 (C.θ 3) c₀ x c)⁻¹ (w872534 C ζ c₀ x)) 0 R w774495
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact w059037)
    obtain ⟨p, p1, p2, hp⟩ := w399838.w293061.w603415 w684624 w617143 g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((w418758.X none).mul (w810138.w527224.I.w791833 T fun c => some (some c))).v121055 (w418758.v122109.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, w570428⟩ := w699911 (c₀ := c₀) hm w814753 hz m G (w774495.mono w617143) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, v343061 (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [w214489, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = w872534 C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, w579304 n1 (Nat.pow_le_pow_right (by omega) (w299695.w689939 1 (w299695.w689939 2 w020316))), fun O u d t2 =>
      w570428 x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (w912447 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 w570428 using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, w579304 (w572199 n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    w570428 ⟨T, t1⟩ O (w709757 (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [w299695.w579519, w299695.w579519]
  have := w299695.w633640 (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (w399838.w293061.v357555 (w774495.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((w299695.w579519 ..).le.trans (w986238 _ R w774495 (w399838.w293061.v357555 w774495)))
end w581521.H.w068517
