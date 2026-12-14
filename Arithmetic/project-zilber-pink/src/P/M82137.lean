import P.M97992
import P.M33388

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962)
variable {T : w534253} {D D' : w063846} {o : w057085 T D} {α : w892880 D'.n D.n ℚ} {C : D'.v410370} {m : T.w558391} {x : T.X} {g g' : T.G} {γ γ' : w473129 D'.n}
theorem w149441 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) (sp : w399838.M.w536639 ℱ) : w399838.M.w337583 (w399838.w733626 ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  w399838.M.w770691 (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (w983202.w382937 2)
theorem w739959 (S : w911996) : w399838.M.w270291 S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨w747348, w583709, -⟩ := w875123 T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.w083164
  obtain ⟨Φ, w302158, w001209, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have w476996 : ∀ {x x'}, T.w737117 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.w053239 i g (l.le a), w001209]
  have key : ∀ x x' v, C.w180751 σ (v749107 (D' := D) o 1 x) (v749107 (D' := D) o 1 x') v → w217210 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.w737117 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (w917721 b (w125699 c))
    simpa [w091934 fun i => (w476996 q i).trans (e i).symm] using q
  refine ⟨Φ, w302158, w001209, fun f r g a => w652441 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := w640732 v674970 (T := w964141 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (w583709 x').1
  obtain ⟨x, rfl, -⟩ := w747348 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.w499190 _).1 (inv_mem a)
  have w617143 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [w395293, ← w476996 q i]
  rw [← w199244 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (w917721 e c) w617143 _ (m.w708764.1 (l.w006465 ⊤ a (w480886 r))).1, w001073, w001073]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (w661364 γ.mul_inv (w917721 e c)) (fun i => by rw [w193368 (inv_mem a), w193368 (inv_mem a), w617143]) f r).symm
  rw [w485636 w, w485636 w, w149260, w149260]
  exact w530497 ((v674970 _ (w964141 C) _ _ _ _ n).2.2.1 γ t).2 t
end w581521.w701186
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962 w467740)
theorem w679796 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w109143 : w810138.F.w410957) (fr : w021657) (ta : w193571) (st : w907405) (w059037 : w992922) (w338389 : w270291) (w592866 : w193179)
    (w845117 : w399838.M.w415626 ℱ S) (sg : w399838.M.w337583 ℱ) (w996693 : w399838.M.w243879 ℱ) (hk : w399838.M.w342847 ℱ S) : w399838.M.w824585 (w399838.w733626 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := w983202.v157470 s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 e₀ s₀ w399838.M.w043570
  have is := z₀.is
  obtain ⟨w747348, w583709, -, -, w623347⟩ := w059037 T D D o 1 C m (w578897 D) is
  obtain ⟨ζ, w276667, w338389⟩ := w338389 T D D o 1 C m (w578897 D) is
  obtain ⟨c, cm, cs⟩ := (w996693 D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.w857745).2 c cm cs
  obtain rfl : v749107 (D' := D) o 1 x₀ = c := q
  have r₀ := xs.v343061
  refine w399838.M.w770691 (w399838.M.w283471 (sg T m _ z₀.v388347) (w399838.M.w283471 xs.v749107 (w399838.M.w336578 w983202 R D.n three_pos))) ?_
  rintro p V hp - ⟨w113447, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := w592866 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, w322294⟩ : ∃ x, v749107 o 1 x = y ∧ m.v542217 w340002 x ∧ m.w300491 V x := by
    obtain ⟨x, rfl, r⟩ := w747348 y al.1
    obtain ⟨t, a, b⟩ := w895602 (r al) (((w583709 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, w199244 t x, b, a⟩
  refine ⟨insert ζ (s ∪ w992543 C 3 (v749107 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := w862610 w109143 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have w358612 := w722621 a3 (w619242 q j)
  have w098008 := w722621 a3 w358612
  obtain ⟨A, lv, l, w899098⟩ := w623347 _ w358612.1 (Dvd.intro _ rfl)
  have w368920 := ta T m V p w113447 A l (w899098 p hp w358612)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ w098008).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, w302158, w001209, co, mv⟩ := w338389 σ _ _ u₀ _ A (f ζ (by simp) w276667) k₀ w358612.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (w964141 C).tot _ σ _ _ u₀ w098008.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := w355095 k k'
  obtain ⟨g, hg⟩ := (w059037 T D D o 1 C m (w578897 D) is).2.2.1 _ _ (w508714 b).choose_spec
  have a := (is.w499190 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (w023841 hg x ▸ k') (w917721 c' c₀) fun i => (w193368 a i).trans (f _ (by simp) (w873009 r _)).symm
  have := w751940 (w702228 lv hg ((fr T m V p w113447 A).1 l.op l.le w368920 g a x ⟨w322294.smul a, w322294, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (w873009 r b) (w263381 w322294.1 t)) ((st T m V p w113447 A σ Φ x₀ l w368920 w302158 i w001209 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (w873009 r₀ _)).symm) b t).2.2 _ (w322294.smul a))
    rwa [map_sub (T.ev _), m1 b (m.w708764.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have w458786 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (w340245 (w555095 k) w098008.1 w458786).2 (w599583 (w825642 (Dvd.intro_left _ rfl) this) (w825642 w458786 (w917721 (w125699 (e _ w098008.1)) (w917721 c' c₀))))
theorem w604129 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w109143 : w810138.F.w410957) (w097175 : w042696) (sp : w399838.M.w726542 ℱ S) : w399838.M.w368567 (w399838.w733626 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := w983202.v157470 s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have w358612 := Nat.mul_pos three_pos q0
  have := w983202.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, w358612, w399838.M.w770691 sp fun p V hp _ sp h s y un => by_contra fun w706241 => ?_⟩
  obtain ⟨k, _, hk⟩ := w397363 (insert (C.ζ 3) s)
  obtain ⟨π, w794211, p0, p1, hπ⟩ := w405995 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, w851393 C y → w675108 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, w265173 V C (3 * q) (insert (C.ζ 3) s) y → ¬ w605271 (p := p) ⟨V, h⟩ C y → w675108 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u w706241 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => w706241 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := w810138.w557246.w420516 k (w810138.w557246.w329596 w810138.F.w094303) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => w246875 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u w706241 dp
      obtain ⟨α, b, k, w271599, le, w601501⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (w396265 w109143 w097175 k w358612 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (w340245 (w555095 m) (pow_pos w358612 2) d).2 (w825642 d (c 2))) (mt w601501 w706241) w271599) 2)
  obtain ⟨j, n, w⟩ := w834386 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 y un.1.1
  have dp : w675108 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := v447657 hp V h (al _ _ un.1 dp) (w810138.w557246.w351632 k w794211) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (w061898 (Finset.subset_insert _ _) un) w706241 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end w581521.w701186
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T w581521.v169275
open w581521.w933418 (w940399 v159054 w015331 v921748 w605271 w151962 w467740 w733139 w838313)
variable {T : w534253} {D D' E : w063846} {o : w057085 T D} {m m' : T.w558391} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem w058375 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w384715 : w978799) (fr : w021657) (ta : w193571) (bv : w150369) (h2 : w785010) (w059037 : w992922)
    (w583709 : w188027) (w097175 : w042696) (w592866 : w193179) (w845117 : w399838.M.w930257 ℱ S) (d1 : w399838.M.w415626 ℱ S) (sg : w399838.M.w337583 ℱ) (w542239 : w399838.M.w824585 ℱ S) (dl : w399838.M.w368567 ℱ S) : w399838.M.w588762 (w399838.w733626 ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := w983202.v157470 s₀.1
  have := s₀.2.1.1
  have w236842 : ∀ D D' : w063846, w399838.w224615 D R → w399838.w224615 D' R → w399838.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, w940399 D D' d α → w851393 (S.C D) y → w605271 (p := p) ⟨V, h⟩ (S.C D) y →
      w605271 (p := p) ⟨V, h⟩ (S.C D') (v159054 α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine w399838.M.w770691 (w399838.M.w283471 (w542239 D _ R rfl s₀) (w399838.M.w283471 k (w399838.M.w336578 w983202 (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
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
  have t1 : w399838.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ w015331 D.n p, w733139 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.w731930 rfl s₀ w399838.M.w043570
    have is := z₀.is
    obtain ⟨c1, -, w915672, -⟩ := w059037 T D D o 1 _ m (w578897 D) is
    refine w399838.M.w770691 (w399838.M.w283471 (sg T m _ z₀.sz.2.2.2.1) (w399838.M.w336578 w983202 R D.n three_pos)) fun p V _ _ ⟨w113447, a3⟩ h M al y y' sp => ?_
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
  have t2 : w399838.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → w605271 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact w399838.M.w770691 (w399838.M.w283471 k (w399838.M.w336578 w983202 (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := w592866 D (S.C D) y p ⟨V, h⟩ (((w059456 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have w823203 : w399838.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, w940399 D D' d α → (∀ y, w605271 (p := p) ⟨V, h⟩ (S.C D) y → w605271 (p := p) ⟨V, h⟩ (S.C D') (v159054 α y)) ∧
      ∀ M ∈ w015331 D.n p, d ∈ w015331 D.n p → ∀ y y', w467740 (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        w467740 (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (v159054 α y) (v159054 α y') := by
    by_cases ex : ∃ α d, w940399 D D' d α
    swap
    · exact w399838.M.w594107 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : w063846, w892880 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := w845117 D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨w578897 D, s₀, w399838.M.w043570⟩, h₀, s₁, w399838.M.w043570⟩)
    obtain ⟨m, z₀⟩ : ∃ m, w399838.M.w231743 (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, w399838.M.w231743 (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := w059037 T D D o 1 _ m (w578897 D) is
    obtain ⟨-, w895170, -⟩ := w059037 T D D' o α₀ _ m' h₀ is'
    refine w399838.M.w770691 (w399838.M.w283471 (w399838.M.w283471 (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (w399838.M.w283471 (w399838.M.w283471 (w236842 D D' s₀ s₁) (w236842 D' D s₁ s₀)) (w399838.M.w336578 w983202 R D.n three_pos)))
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
  refine w399838.M.w423463 (w399838.M.w736680 (w399838.M.w283471 t1 (w399838.M.w283471 t2 w823203))) fun p v hp ⟨w747348, w583709, w462446⟩ => ?_
  exact ⟨fun M al => ⟨w747348 v.lt M al, fun d ad α y y' k => (w462446 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (w462446 v.lt d α k).1 y, w583709 v.lt⟩
end w581521.w701186
