import P.M32041
import P.M84981

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T w581521.v169275
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962 w467740 w733139 w838313)
variable {T : w534253} {D D' E : w063846} {o : w057085 T D} {m m' : T.w558391} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem w461172 (a : m.w300491 V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.w217210 V A (t • x) x := ⟨a.v791575 (w177947 V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact w900016 V i u
  have e := w075451 f x 1
  rw [one_smul] at e
  rw [← e, ← w075451, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (w263381 a.1 (w064678 b j))) zero_le (k j)⟩
theorem w894007 (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.w217210 V A (s • g • x) (s' • x)) : m.w217210 V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.w067924, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (w074953.1 c.2.1).2
  obtain ⟨i, r⟩ := v928440 k
  have e := c.2.2 _ (m.w152723 le (m.w643224 V i))
  rw [w395293 (s * s'⁻¹), w193368 a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((w461172 (c.2.1.smul a) e).2.2 f b)⟩
theorem w794623 (i : m.v463352 V m' g) (w391106 : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.w217210 V A x x') : m'.w217210 V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.w708764.2 ⟨fun a r => by
      rw [← w735624, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, w735624, (m'.w708764.1 b).1 _ (w391106 a r)], (m.w708764.1 ((i.1 _).1 (by
        rw [v074746]; exact m'.w708764.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.w708764.1 b).2⟩))).2⟩)
    rwa [w001073, w001073, inv_inv] at this⟩
theorem w316940 {α : w892880 D'.n D.n ℚ} {γ : w473129 D.n} (h : w940399 D D' d α) (a : γ ∈ D.w499190 (M * d ^ 2)) :
    ∃ γ' ∈ D'.w499190 M, α * w277309 γ.1 = w277309 γ'.1 * α := by
  obtain ⟨β, k, w456038, w475049⟩ := w790773 h
  obtain ⟨A, eA⟩ := w274327 h
  obtain ⟨B, eB⟩ := w274327 k
  choose Z w512847 using w751940 a
  have e0 : w277309 γ.1 = 1 + ((M : ℚ) * d ^ 2) • w277309 (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : w277309 (1 + (M : ℤ) • (A * (of Z * B))) = α * (w277309 γ.1 * β) := by
    rw [w199386, w069287, w608345, Int.cast_natCast, w418333, w418333, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, w475049, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := w728312 (M := M) (e ▸ w285445 (w138600 (w138600 k (w508714 a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, w456038, Matrix.mul_one]⟩
theorem w370358 {α : w892880 D'.n D.n ℚ} {β : w892880 E.n D.n ℚ} {δ : w892880 E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : w940399 D' E d δ)
    (l : w816164 o α (M * d ^ 2) A) (l' : w816164 o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := w316940 k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem w284799 (c2 : F.w171972) : w978799 := fun _ _ a _ b => w240050.w707307.v456095 c2 a b

theorem w335914 : w931785 := by
  classical
  intro w109143 w059456 w384715 w845117 sg fr ta bv h2 w059037 w583709 w097175 w592866 w542239 dl S D D'
  have w236842 : ∀ D D' : w063846, w274932 fun p V => ∀ h d α y, w940399 D D' d α → w851393 (S.C D) y → w605271 (p := p) ⟨V, h⟩ (S.C D) y →
      w605271 (p := p) ⟨V, h⟩ (S.C D') (v159054 α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine w770691 (w283471 (w542239 D (S.C D)) (w283471 k (w336578 D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have w042049 := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ w992543 (S.C D) (3 * d ^ 2) y)) _ (w396265 w109143 w097175 e q (Finset.mem_insert_self _ _)
      (w061898 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := w862610 w109143 w042049 (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact w917721 (w875217 w384715 n' n w042049) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, w940399 D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : v921748 p) {N}, w161820 m v.V p →
      N ∈ w015331 D'.n p → 3 ∣ N → ∃ A, w816164 o α N A ∧ m.v080436 A ∧ m.w862183 v.V A ∧ ∀ x x', w467740 v C N 0 (v749107 o α x) (v749107 o α x') ↔
        ∃ s s' : ℂˣ, m.w217210 v.V A (s • x) (s' • x') := fun h is p v N w113447 al t =>
    let ⟨A, a, b, c⟩ := (w059037 _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ w113447 A b (c p w113447.1 al)
    ⟨A, a, b, e, w583709 _ _ _ _ _ _ _ h is p v N A w113447 al.1 t a e⟩
  have t1 : w274932 fun p V => ∀ h, ∀ M ∈ w015331 D.n p, w733139 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := w719260 w845117 (S.C D)
    obtain ⟨c1, -, w915672, -⟩ := w059037 T D D o 1 _ m (w578897 D) is
    refine w770691 (w283471 (sg T m o.can.1) (w336578 D.n three_pos)) fun p V _ _ ⟨w113447, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (w578897 D) is ⟨V, h⟩ w113447 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.w499190 g).symm
    obtain ⟨A, l, n, w368920, k⟩ := lv (w578897 D) is ⟨V, h⟩ w113447 (w722621 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, w933418.v083616 (w277309 γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p w113447 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.w499190 g).1 a
      exact ⟨γ, b, w023841 e x ▸ (k _ _).2 ⟨s, s', T.w067924 g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := w915672 _ _ (w508714 a).choose_spec
      have b := (is.w499190 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((w023841 e x).symm ▸ sp)
      exact w702228 l e ((fr T m V p w113447 A).1 n.op n.le w368920 g b _ (w894007 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : w274932 fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → w605271 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact w770691 (w283471 k (w336578 D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := w592866 D (S.C D) y p ⟨V, h⟩ (((w059456 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have w823203 : w274932 fun p V => ∀ h d α, w940399 D D' d α → (∀ y, w605271 (p := p) ⟨V, h⟩ (S.C D) y → w605271 (p := p) ⟨V, h⟩ (S.C D') (v159054 α y)) ∧
      ∀ M ∈ w015331 D.n p, d ∈ w015331 D.n p → ∀ y y', w467740 (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        w467740 (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (v159054 α y) (v159054 α y') := by
    by_cases ex : ∃ α d, w940399 D D' d α
    swap
    · exact w594107 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : w063846, w892880 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := w845117 D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨w578897 D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := w059037 T D D o 1 _ m (w578897 D) is
    obtain ⟨-, w895170, -⟩ := w059037 T D D' o α₀ _ m' h₀ is'
    refine w770691 (w283471 (w283471 (sg T m o.can.1) (sg T m' o.can.1)) (w283471 (w283471 (w236842 D D') (w236842 D' D)) (w336578 D.n three_pos)))
      fun p V _ _ ⟨⟨w113447, w726247⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := w790773 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := w790773 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (w138600 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : w427199 D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : w427199 D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g w113447 fun x r a => ((w895170 _).2.2.2 p ⟨V, h⟩).2 ((w485636 e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ w726247 fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((w485636 e2 x).symm ▸ f' h d β _ k' ((w895170 x).2.1 r)
      (((w895170 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.w300491 V (s • x)) ↔ ∃ s : ℂˣ, m'.w300491 V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.w067924 g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.w067924, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact w485636 e1 x ▸ ((w895170 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (w285445 k).2.1
    obtain ⟨A, l, n1, w368920, w674330⟩ := lv (w578897 D) is ⟨V, h⟩ w113447 (w722621 (w722621 a3 al) (w619242 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', w570428, -, w399631⟩ := lv h₀ is' ⟨V, h⟩ w726247 (n ▸ w722621 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', w074350, et', -⟩ := lv h₀ is' ⟨V, h⟩ w726247 (n ▸ w722621 a3 (w619242 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (w674330 x x').1 sp
    rw [← w485636 e1, ← w485636 e1]
    refine (w399631 _ _).2 ⟨s, s', ?_⟩
    rw [← T.w067924, ← T.w067924]
    exact w794623 (h2 T m m' V p g A B o.can.1 w113447 w726247 n1.le w074350.le w368920 et' (fun a r => w570428.le (w370358 e1 k l l' a r))
      (by simpa only [inv_inv] using w370358 e2 k' l'' is.w499190) q) (w370358 e1 k l l') c
  obtain ⟨N, a, b⟩ := w283471 t1 (w283471 t2 w823203)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨w747348, w583709, w462446⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨w747348 v.lt M al, fun d ad α y y' k => (w462446 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (w462446 v.lt d α k).1 y, w583709 v.lt⟩

end w581521.w701186
