import P.M96289
import P.M89270
import P.M79423
import P.M34438
import P.M72725
import P.M97688
import P.M10027
import P.M14546
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix v747052 w725121
open W (w039537 w093127 w997872 w409063 w921278 v699051 w748115)
open w926680 (w806956 w300119 w925012 w277309 w190434 w860323)
variable {m X Y B : ℕ} {D D₀ : w063846} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {y : w295602 D.n ℝ} {q : ℚ} {α : w427199 D.n ℚ} {γ : w473129 D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem w472443 (C : ℕ) : ∃ (u : ℕ → ℕ), w399838.w930260.w213904 (w399838.w930260.w943200 C) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (w708367.w962675 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem w673572 (w857745 : w260610) (w419095 : w860323) (w613781 : w184742) (w744003 : w135086) (w620623 : w519305) (w336303 : w334225) (w698839 : w512857) (w730204 : w203041) (w261767 : w747308) (w986635 : w011635.w124727) :
    w360771 := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, w652736, a₀, z₀, e₀, w996675, w564077, sub⟩ := w399838.w930260.w647180 cr
  choose H φ₀ c₀ y' s₀ h1 h2 w704652 H₁ φ₁ c₁ e₁ h4 h5 w911673 h7 w113818 using sub
  replace w564077 := w564077.le
  replace w704652 := fun i => (w704652 i).le
  replace w113818 := fun i j => (w113818 i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := w399838.w930260.w588642.mono (j := 0) ⟨fun R s i =>
    ⟨w704652 i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (w113818 i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have w331914 : w399838.w930260.w488775 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => w564077 R s.1.2⟩
  have w674276 : w399838.w930260.w488775 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.w943200 m₀) 0 := ⟨fun R s => (w564077 R s.1.2).2.1⟩
  obtain ⟨c1, q, w744003⟩ := w744003 _ _ _ _ _ _ _ _ _ w996675 (w613781 _ _ _ _ _ _ _ _ _ w996675) n
  obtain ⟨η, w512593, w336303⟩ := w336303 _ _ _ _ _ _ _ _ _ w996675
  obtain ⟨c2, _, -, w261767⟩ := w261767 _ _ _ w996675.cut n
  choose w915672 w459993 w620623 using fun m => (w620623 n m).ex
  choose w905775 w545248 w730204 using fun m => (w730204 m).ex
  choose w383179 w587767 w419095 using fun m => (w536859 w419095 m).ex
  choose w550517 w602661 w986635 using fun i j => (w986635 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ w996675 (h1 i) (h2 i) (h4 i j) (h5 i j) (w911673 i j) (h7 i j) n).ex
  replace w602661 : ∀ i j, w399838.w930260.w488775 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.w943200 (w550517 i j)) (w399838.w930260.v836415 72) := fun i j => ⟨fun R s => (w602661 i j).le R
    ⟨w564077 R s.1.2, (w704652 i R s.1.2).1, (w704652 i R s.1.2).2.2.1, (w113818 i j R s.1.2).1.1, (w113818 i j R s.1.2).1.2.1, (w113818 i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := w399838.w930260.w226393.w950578 ((w399838.w930260.w430761 D₀ y₀ t₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + w915672 x.1 + w905775 x.1 + w383179 x.1 + w550517 x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, w189078, w097175, u1, w780697⟩ := w472443 C
  refine ⟨c, q, η, w512593, fun D ι X t B s l w910061 ex => ?_⟩
  clear w564077 w704652 w113818 w331914 w674276 w459993 w545248 w587767 w602661
  obtain ⟨m, ρ, ψ, a, z, e, R, w265582⟩ := w744003 D ι X t s l w910061 ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => w996675.cut.w996675.1.1
    (funext fun i => (i.cast z).elim0))).trans (w265582.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, w514042, w261767⟩ := w261767 D ι X t s l w910061 ex
  have w223984 := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have w501625 := (u1 (u (u (X + B)))).2.1
  have w822701 := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (w780697 (Nat.le_add_right _ _) h).trans
    ((w097175 (w097175 (w097175 (w097175 (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := w978046 R (w780697 (Y := X + B) (by omega) (by omega))
  replace w265582 := w392172 w265582 (w780697 (Y := X + B) (by omega) (by omega))
  replace w910061 := w651009 w910061 (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, w435652, w087881⟩ := w620623 m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, w247127, w698839⟩ := (w698839 n m).choose_spec D _ _ _ _ _ _ _ _ _ l R w514042
  obtain ⟨g', w656176, σ, Z, w617143, w730204⟩ := w730204 m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 w247127 ⟨_, w603763 R R.cut.2.1, (w564880 R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := v594768 (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have w887010 := rank_le_width (e 0)
  choose α hα using fun i => v718188 w857745 s B (t i)
  have key : ∀ i l, w925012 D B (t i) l → ∃ e' S S', w062698 ρ ψ a (w093127 (α i l)) (e i) e' ∧ w921278 (u (u (X + B))) e' ∧ (∀ γ ∈ D.w499190 3,
      w277309 γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * w277309 γ → w062698 ρ ψ a (w093127 (w277309 γ * α i l)) (e i) e') ∧
      v080436 ρ ψ a e' z e (w039537 ι y₀) q i l ∧ w664428 (g := g + g') (g' := g') ψ e' S S' ∧ w806956 (u (u (u (X + B)))) S ∧ w806956 (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', w747348, w583709, w462446⟩ := w435652 B _ i (hα i l h).1
    have o := ((w261767 i).2.2.2.2 B l h).1
    have V := v836415 R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (w708367.v258651 o).e, (w708367.v258651 o).h⟩, o.2.2.2⟩ w747348
    replace w583709 := w522308 w583709 (w780697 (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := w419095 m ψ e' g g' _ p.cm.1 p.cm.2.1 (w522308 R.den.2.1 (by omega)) (w522308 R.den.2.2.1 (by omega)) w583709 V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', w747348, w583709, w462446, V, F, w522308 d (w780697 (by omega) (by omega)), w522308 d' (w780697 (by omega) (by omega))⟩
  choose! e' S S' w456038 w475049 w303567 V F w824431 w353047 using key
  refine ⟨g + g', by omega, α, fun i l k => w456816 (S i l) (S' i l) (ρ k, 0), fun i l => v833724 ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ w733344 T y f k => ?_, fun H' φ ι' s' B' j l' w747348 w583709 w462446 w810668 w623347 w355749 => ?_⟩⟩
  · have hx : ∀ i, x ∈ w409063 D (w093127 (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := w336303 D ι _ t m ρ ψ a z e q w910061 ex R w265582 B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, w456038 i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, w560602, w531508⟩ := w730204 _ _ (fun i => e' i (l i)) _ (w603763 R k.1.1.1) (w544379 p (.refl _) (w220290 p x).symm).symm
      (w681043.1 (w035468 p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', w475049 i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (w698839 f _ x f1 r)
    have w221971 : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : w810138.v460876 g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := w780697 (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := w905775 m) (by omega) (by omega)
    refine ⟨_, w563042 R (V _ _ (h 0)) (F _ _ (h 0)) (w617143 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (w617143 1).1 (hx 0) (hx 1) (w824431 _ _ (h 1)) (w353047 _ _ (h 0))
      (w522308 a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, w221971]) (by rw [a3, mul_assoc, w221971]) w560602 ?_
      (w531508.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [w325014, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨w802905, w538570, w179563⟩ := (w261767 i).2.2.2.2 B l h
    have := w780697 (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := w780697 (A := u (X + B)) (Y := u (u (X + B))) (c' := w905775 m) (by omega) (by omega)
    exact w321856 R (V i l h) (F i l h) (w617143 i).1 ⟨w802905, w538570, w522308 w179563 (by omega)⟩ (w824431 i l h) (w353047 i l h) (by omega) (w617143 i).2.1
      (fun A v => ⟨((w617143 i).2.2 A v).1.trans (by exact_mod_cast b), ((w617143 i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := w930779 w926680.A.v424036 w857745 s w733344 h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ w733344
    obtain ⟨A, a1, a2, a3, w560602⟩ := w087881 γ w733344
    have o := w708367.w439204 (hα i _ h').1.1
    have b := w780697 (A := u (X + B)) (Y := u (X + B)) (c' := w915672 m) (by omega) (by omega)
    have := w303567 i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (w277309 γ) (α i l), ← (hα i l h).2.1, ← mul_one (w277309 γ'), ← o,
        ← mul_assoc (w277309 γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (w277309 γ⁻¹), (w745033 γ).2, one_mul])
    rw [← v, w083786] at this
    have hy := w003778 w733344 (show y ∈ w409063 D (w093127 l) from ⟨k.1, f⟩)
    rw [← w590317] at hy ⊢
    exact w868153 R (V i l h) (F i l h) (w617143 i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (w824431 i _ h') (w353047 i l h) (w522308 (w475049 i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ w915672 m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (w560602 x).trans (by rw [← w590317]; rfl)) (w456038 i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, w986635⟩ := w986635 i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (w651009 w910061 (by omega)) ex
    (w978046 R (by omega)) (w392172 w265582 (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, w522308 (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (w456038 i l h) (w522308 (w475049 i l h) (by omega)) w747348 w583709 w462446 (w651009 w810668 (by omega)) w623347 (w921753 w355749 (by omega))
  obtain ⟨d, d2, d3⟩ := v709014 R (V i l h) (F i l h) (w617143 i).1 (w824431 i l h) (w353047 i l h) ((Set.image_mono fun _ v => And.left v).trans w747348.w373349.le) d0
    fun N G n0 => w986635 N G _ n0 rfl
  have v1 := w097175 (w097175 (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have w490815 := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (w780697 (by omega) (by omega))) (Nat.mul_le_mul (w097175 v1) (w097175 v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩
end w581521.w569026.w769078
