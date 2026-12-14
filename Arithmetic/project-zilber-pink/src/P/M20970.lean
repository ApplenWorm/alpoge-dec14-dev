import P.M25802
import P.M26673
import P.M44147

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix w581521 w892357
variable {g r : ℕ} {B : w892357 g}

theorem w869190 (a : w481439) (b : w037870) (P : w473129 B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    w228282.w869835 c p.1 → B.E.v035323 P c (B.v687841 p) → w668408 l p → w117227 l N → ∃ v, w704127 l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.w576602 g r c hc
  obtain ⟨C, w222901⟩ := b.w120055 B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, w911673⟩ => ?_⟩
  obtain ⟨H, L, w747348, w583709, w462446⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := w222901 _ _ N' h2 (w747705.w405687 h3.2) w911673
  have w570428 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ w570428 le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (w747348 _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ w570428 le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans w583709.symm,
    ⟨L, fun k i j => y _ (w747348 k i j).2, w462446⟩, N', w911673.1, v2⟩

theorem w196621 (a : w481439) (b : w037870) (l1 : w436873) (w079641 : w968803) : w477166 := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := w869190 (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := v130188 (g := g) (r := r) a.G.w667821 a.G.w513605 hM hc
  obtain ⟨n', _, w903369, w731638, w969539⟩ := w885558 b.aut b.w059429 hM b.slice b.w236842 b.w467459 h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : w810138.w300491 (g + r)), w228282.w439201 U T < m ∧ w228282.w928543 U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := w830823.v738330 (fun i : (n × n') × Fin m × Fin m => w361913 (β := β) (δ := δ) a b (v769418 b.aut b.w059429 (g1 i.1.1) (w731638 i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (w903369 := {q | v035323 P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := w969539 _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, w080042, rfl, w773159, w126696, w884570, w597132⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, w780697, w991243, u4⟩ := hF p m
      ⟨u1, u4, u1.1, w780697, hd N _ p n1 u1.1 u1.2.2 w780697 w991243⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := w748931 a b l1 w079641 r1 r2 w080042 w773159 w126696 w884570 fun t m => (w597132 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, w080042, rfl,
    fun t m => (w597132 t m).1, t2⟩

end w175273.N
