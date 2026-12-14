import P.M21187
import P.M29911

set_option autoImplicit false
noncomputable section
namespace w581521.H.w068517
open MvPolynomial w810138.w250134.w036596 w581521.H.w933133 w581521.H.w638885 w581521.w063846
open w810138.w250134 hiding w497977
open w810138.F (v343061)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem w831684 {f : ℕ → ℕ} (k : ℕ) (h : w036596.w497977 f) : w036596.w497977 fun X => f X ^ k := w810138.w250134.w497977.pow k h
theorem w536944 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (w059768 w) a = 0) : p.eval₂ (w059768 fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, w059768 w (p.coeff k) ∈ A := fun k => w713358 A hw _
  rw [← v767216 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, v082918 φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [v939105 φ (m k) (pow_mem ha k), v855644 φ ha]; exact congrArg (· * _) (w921950 φ hw _).symm
theorem w606148 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ w455416 w) :
    val φ a ∈ w455416 fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := w925199.1 h
  w925199.2 ⟨p, m, w536944 φ hw ha e⟩
theorem w241358 {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem w709757 {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem w572199 {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem v248192 {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (w036596.w497977.const (Fintype.card ι)).mul (w831684 (Finset.univ.sup c) w036596.w497977.v011996)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 w570428 using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, w579304 (w572199 fun i => w579304 (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), w570428 i⟩⟩

variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : w295602 D.n ℝ}
abbrev w872534 (C : D.v410370) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : w295602 D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (v343061 (C.θ 3) c₀ x)
theorem w214489 (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (w059768 w)) (g := w059768 fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [w059768]) f
theorem spec (hm : w273445) (hz : w182391 C ζ) (Λ : w046264 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = w872534 C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (w066881 : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = w872534 C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.w731930 g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [w214489, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← v767216 φ, ← z, w921950 φ (Sum.forall.2 ⟨m1, w066881⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem w560058 [IsAlgClosed K] (Λ : w046264 C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = v343061 (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), w153745 q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (w059768 u) (V a) = 0 := by
  obtain ⟨q, w087246, w105579⟩ := Λ.small c₀
  have e : j.comp (w059768 u) = w059768 (v343061 (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w059768, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (w059768 u))).mem_range_of_isRoot (w087246.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact w105579 p hp p0 a)
  exact ⟨q, V, w087246, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact w105579 p hp p0 a)⟩⟩
theorem w886124 (Λ : w046264 C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem w774972 (hm : w273445) (w814753 : w435170) (hz : w182391 C ζ) (m : ℕ) (G : w141995 (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = w872534 C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, w046264 C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : w377109 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = w872534 C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← w214489, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := w354424 fun c => G.int (some (some c))
  obtain ⟨c2, w814753⟩ := w814753 G.n
  have y := (w036596.w497977.v011996.add (w036596.w497977.const c1)).add (w036596.w497977.const G.M)
  obtain ⟨e, he⟩ := (w036596.w497977.const G.M).add ((w036596.w497977.v011996.mul w036596.w497977.v011996).mul (w831684 c2 (((w036596.w497977.const (m + 2)).add
    ((w628414 (w628414 y)).add (w036596.w497977.const 1))).add (w831684 m (w831684 2 (w036596.w497977.mul (w831684 (Fintype.card (Fin (C.r 3)))
      ((w036596.w497977.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := w560058 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := w245160 G.bas (Y := Y + c1 + G.M) (w259692 hq' (by omega)) (w259692 hq (by omega)) G.pos
    (w579304 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(w357067.v910903 i).mono (by omega) (w755410 _), w176578 _ i⟩) eq
  dsimp only at he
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

theorem v456095 (w853816 : w273120) : w167715 := by
  intro eqn hm w814753 D C ζ hz m
  choose ℒ l1 w079641 w166225 using fun w : Fin (C.r 3) × C.𝒯 3 => w566256 w853816 hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = w872534 C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := v248192 fun i : Σ w, ℒ w => w774972 (c₀ := i.1.1) hm w814753 hz m i.2.1 (w079641 _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((w079641 _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((w079641 _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = w872534 C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, v343061 (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := w166225 (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, v343061 (C.θ 3) c₀ x c)⁻¹ (w872534 C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, w570428⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine w570428 x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (w709757 n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (w912447 (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end w581521.H.w068517
