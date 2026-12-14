import P.M17148
import P.M86607
import P.M91968
import P.M49364
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (w954675)
open Lie (v298013)
open w692049 (v080436 w277309)
open w933418 (w940399 v159054 v083616)
open E.w344946 (v325187 w327887)
variable {D : w063846} {p d M N : ℕ} {α : w427199 D.n ℚ} {a b k τ τ' : w427199 D.n (w119390 p)} {q q' : w661628 p} {r : ℝ}
def w061877 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} _ _ => w149144 D p
theorem w508405 (w255345 : w205585) (w292208 : w824948) {C : D.v410370} (g : w837581 D C) : w399838.Y.w213904 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 C).v873474 (w399838.Y.w943200 g))) (w399838.Y.v836415 4) w399838.Y.w943200 fun N => 0 < N ∧ ∀ (p : ℕ) (q : w661628 p),
    (∀ a, v298013 D.L a → a ^ N ∈ w164460 D q) ∧ ∃ cl : w427199 D.n (w119390 p) → Fin N, ∀ a b, v298013 D.L a → v298013 D.L b → cl a = cl b → a * b⁻¹ ∈ w164460 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.w763651
  rw [← hP] at e
  obtain ⟨N, w314287, h1, cl, h2⟩ := w292208 _ _ _ σ
  refine ⟨N, w314287, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := w344779 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : w427199 D.n (w119390 p) →+* w427199 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(w391106 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, v298013 D.L a → v298013 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (w883293 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ w476069.G g.H₀ ⊤ ⊤ → a ∈ w164460 D q := fun a h => let ⟨_, m, k⟩ := w214139 P.mul_inv e (w497017 w255345 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem w391851 (w292208 : w824948) {C : D.v410370} (e : w579524 D C p) (h : v083616 α ∈ U D.L ℂ) {c : w933418.w289150 e.w C e.s M} {x y E} (on : c.w662836 x y E) :
    ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E := by
  have g2 : U e.s.L ℂ ≤ w476069.G e.H ⊤ ⊤ := e.hH.2.1 ▸ w789335 w292208 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := w404988 (L.w084195 D.mem) (e.hH.2.1 ▸ e.hH.1.w825663) f1 f2
  exact (w214139 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem w783494 : w591548 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, w558873 h3 (w859955 g), fun M m _ => w818611 v387606 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := w403020 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, w747348, w583709⟩ := w231073 h3 e m
    refine ⟨a * b, w459576 a1 w747348, fun M m c => w206640.2 fun q => w153377.trans ?_ ((w206640.1 (a2 M m c) q).w040872
      (w206640.1 (w583709 M m c) q) (norm_nonneg _) (w688415 _) (w367226 w747348))⟩
    have := (w206640.1 (w818611 v387606 (L.w204442 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, w418333, w439922] at this⟩
variable (w874362 : w476069.w334230) (w255345 : w205585)
include w874362 w255345
theorem w995030 (h : a ∈ w234091 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : w153377 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ w164460 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine w641518 w874362 w255345 (L.w084195 D.mem) (w468587 (ψ q) (w606218 h3 h)) (pow_nonneg (w252948 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (w252948 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (w951349 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem w717527 (h : k ∈ w784683 D p 3) : k ∈ w164460 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  w995030 h3 w874362 w255345 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact w206640.1 h.2.1 _)
theorem w174731 (h : k ∈ w056596 D p) : k ∈ w164460 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (w073250 v387606 q 2)
  have := mul_mem (w014646.2 (w014646.1 (w717527 h3 w874362 w255345 (w558873 h3 (w859955 g))))) (w995030 h3 w874362 w255345 (q := q) (j := 2)
    (w893178 (w803180 (w991288 (w316940 g))) (w676386 h)) (by have := q.1.2.two_le; omega) (by
      rw [← w753809 (w316940 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, w002485, ← one_mul ‖_‖]
      exact (w719297 _).mul (w206640.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, w735497 (w316940 g), one_mul] at this
theorem w359224 (h : k ∈ w784683 D p 3) : k ∈ w164460 D q := by
  have := w717527 h3 w874362 w255345 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (w014646.2 (w014646.1 (w378865 (w174731 h3 w874362 w255345 h2) this))) (w174731 h3 w874362 w255345 h2)
theorem w561501 (w292208 : w824948) (w597550 : E.w102596 D) {C : D.v410370} (e : w579524 D C p) (q : w661628 p) : a ∈ e.w611110 ↔ a ∈ w234091 D p ∧ a ∈ w164460 D q := by
  have hk : (w825663 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.w825663
  have g1 : w476069.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ w497017 w255345 e.hH.1
  constructor
  · rintro ⟨d, α, k, w456038, a1, rfl, h⟩
    refine ⟨w893178 (w803180 a1) w456038.1, mul_mem (w014646.2 ?_) (w359224 h3 w874362 w255345 w456038)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
    obtain ⟨c, m, x, E, on⟩ := e.w369873.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, w207706, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, w624511⟩ := w404988 (L.w084195 D.mem) hk f1 f2
    have w886459 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [w624511, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := w835974 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (w624511 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w975880 (w886459 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, w886459 x⟩) (g1 m')
    have c1 : S * E ∈ v325187 D.L ℂ := w327887.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact w241278 w597550 (w009972 := 1 - S * E) (fun x => (w207706 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, w164677 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, w456038⟩, h⟩
    exact ⟨d, α, k, w558873 h3 w456038, a1, rfl, fun _ _ _ _ _ => w391851 w292208 e (w014646.1 (w378865 (w174731 h3 w874362 w255345 w456038) h))⟩
omit h3
theorem w425176 (w292208 : w824948) : w786381 (w185926 := (w399838.Y.v836415 7)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ d α, w940399 D D d α → w342685 p α ∈ w784683 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.w662836 x y E →
    ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => w391851 w292208 e (w014646.1 (w717527 h3 w874362 w255345 m))⟩
theorem w794554 (w292208 : w824948) (w763651 : w937554) : w156485 := fun D _ g s => by
  obtain ⟨N, w314287, h⟩ := w508405 w255345 w292208 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => w561501 (a := a) h3 w874362 w255345 w292208 (w763651 D _ s g.w641148).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨w606218 h3 m, (k (w268028 p).some _).2 ⟨w905408 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (w606218 h3 m)) 3⟩⟩⟩
theorem w272736 (w292208 : w824948) (w763651 : w937554) (w110666 : E.w416950) (w840255 : w061877) : w843167 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := w255345 _ D.L (L.w084195 D.mem)
  obtain ⟨c', -, w840255⟩ := w840255 D C g s
  have w597550 := (w763651 D _ s g.w641148).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => w561501 (a := a) h3 w874362 w255345 w292208 w597550 e q
  obtain ⟨q⟩ := w268028 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => w231073 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨w676386 w290344, fun a m => ⟨(w606218 h3 m).1, (w690378 h3 m).2, fun _ => w893178 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨w676386 w290344, one_mem _⟩, fun a m => ⟨(w606218 h3 m.1).1, ⟨(w690378 h3 m.1).2, w378865 m.2 (by
        rw [w994853 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨w893178 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨w932978, fun a m => ⟨(w606218 h3 m.1).1, w520097 h3 m, fun _ => w459576 m⟩⟩
  · have u := (w606218 h3 m).1
    obtain ⟨d, α, k, a1, rfl, w456038⟩ := m
    refine ⟨d, a1.1, u, (w039603 a1.1).2 fun q => ?_, (w039603 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (w228848 a1).mul (w866055 w456038) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, w803080 a1]
      simpa only [one_mul] using (w396064.1 (w558873 h3 w456038).2.2 q).mul (w228848 (w991288 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := w086941 h3 (w840255 p e eg (by omega)) m
    exact ⟨d, _, a1, w991288 a2, by rwa [inv_eq_left_inv (w735497 a2)]⟩
  · obtain ⟨u, u1, w780697⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := w329327 h3 w110666 w597550 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, w676020 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [w780697 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end w581521.w380013.B
