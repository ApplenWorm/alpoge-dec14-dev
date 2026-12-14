import P.M85511
import P.M76773
import P.M41596
import P.M10155

set_option autoImplicit false
namespace w399838.w020585
open w581521 w693945 w418758 w260135
open w810138 (w613553)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem w856897.up (h : w856897 j R P) (e : j ≤ k := by decide) : w314287 (A k R) P := h.imp fun _ h => ⟨w693945.up h.1 e, h.2⟩
theorem w314287.le (h : w314287 R P) (e : R ≤ R') : w314287 R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem w014652 {F : ℕ → ℕ} (g : w265480 F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← w400815]
    exact (g.le _).trans (g.mono i)
theorem w290572 (g : ℕ) : Fintype.card (w613553 g) = g + g := by simp
theorem w172957 {S : w911996} (f : w417289 S) (sg : w149537) (B : w524132 R) {D : w063846} {g : ℕ} (n : D.n ≤ R) (d : (w825663 D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : w856897 60 R (w283107 S D g) := by
  obtain ⟨a2, l1, w079641, -, -, -, -, -, -, w624511, -, -, a3, w271599, c2, f1⟩ := f.w412269
  obtain ⟨w924829, w485162, w510753, -, w753228, w748634, w412269, -⟩ := f.xs
  have w575353 := w999878.w380681 l1
  have r1 := w999878.w628349 l1 w924829
  have i : Fintype.card (w613553 g) ≤ A 1 R := (w290572 g).trans_le (w693945.ad B (w693945.v381367 h) (w693945.v381367 h))
  have G : 4 * Fintype.card (w613553 g) ≤ A 2 R := w693945.v665522 B (w693945.w220534 B (by decide)) i
  have z := sg _ _ (w693945.w641148 B) G
  rw [w400815] at z
  have B' := w693945.w641148 (j := 9 + 2) B
  have := w210412 (w693945.w641148 (j := 20) B') l1 w412269 r1 (w999878.w922263 (w999878.w155686 l1)) rfl (w693945.v381367 (w693945.up G))
    (w837581.w964169 B' l1 w485162 w575353 r1 D (w693945.up i)).up (w167404.w900886 B' a2 l1 w924829 w485162 w575353 r1 D z.io (w693945.v381367 n) (w693945.v381367 d))
    (w231140 B' l1 w575353 r1 (w999878.w155686 l1) D z.io).up (w345778.w406310 B' r1 (w643057.w420516 w167885.w070497.v989340) w016464 D z.io).up
    (w307310.w361895 B' a3 w748634 w510753 w753228 r1 S D z).up (w636680 B' l1 w079641 w624511 z) (w358317 B' l1 w079641 w271599 c2 f1 z).up
  exact this.imp fun _ h => ⟨w693945.up (h.1.trans_eq (w400815.trans w400815)), h.2⟩
theorem w395834 {S : w911996} (f : w417289 S) (sg : w149537) (B : w524132 R) {g : ℕ} (h : g ≤ R) : w856897 45 R (w902060 g) := by
  obtain ⟨-, l1, w079641, w285968, w924829, w497427, w485162, w811016, w599009, -, -, a1, -, w271599, c2, f1⟩ := f.w412269
  have G : w997872 g ≤ A 3 R := by
    rw [w997872, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, w290572]
    exact w693945.v665522 B (w693945.v381367 h) (w693945.v665522 B (w693945.ad B (w693945.v381367 h) (w693945.v381367 h)) (w693945.w220534 B (by simp)))
  exact (w442201 (w693945.w641148 (w693945.w641148 B)) l1 w079641 w285968 w924829 w497427 w485162 w811016 w599009 a1 w271599 c2 f1 (sg _ _ (w693945.w641148 B) (w693945.v381367 h)) (sg _ _ (w693945.w641148 B) G)).imp
    fun _ h => ⟨w693945.up (h.1.trans_eq (w400815.trans w400815)), h.2⟩

theorem w880383 (kf : K.w663842) (w733006 : w529003) (sg : w149537) {F : ℕ → ℕ} {S : w911996} (f : w417289 S) (w779923 : w265480 F) (lc : w682172.w001338 F) :
    w648070 S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, w079641, -, -, -, -, -, -, -, base, a1, -, w271599, c2, f1⟩ := f.w412269
  obtain ⟨w924829, w485162, -, t1, w753228, -, -, w509020, gen⟩ := f.xs
  obtain ⟨w269440, ne, w408590, w102136, w378702, w665164, log, w929797, w319400, mk, x⟩ := f.e
  have n := i.sz.1
  have d := w451517 B i.sz
  obtain ⟨w908345, t, tor⟩ := w062698.w506182 B w269440 ne w408590 w102136 w378702 w665164 x kf w733006 a2 log w929797 w319400 mk w302044 w016464 (v413950.v078602 a2) w509020 gen i e
  obtain ⟨w879939, e₀, w410163⟩ := e.1
  obtain ⟨c₀, c₁, w592866⟩ : w856897 5 R (w666061 D) := ⟨_, w693945.v665522 B (w693945.w249014 B (w693945.v381367 n)) (w693945.ad B (w693945.w220534 B (by decide)) (w693945.w857491 B (w693945.v381367 n) (w693945.w220534 B (by decide)))),
    fun y m => let ⟨_, h⟩ := v413950.v078602 a2 D; ⟨(h y m).1, (h y m).2.1, v413950.w973664 a2 D y m, (h y m).2.2.2⟩⟩
  have re := (w723363 W.w345583 a2 w924829 w485162 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.v665522 B (w693945.w857491 B (w693945.ad B (w693945.v381367 n) (w693945.w220534 B (by decide))) (w693945.v381367 n)) (w693945.w220534 B (by decide)))
  have B₁ := w693945.w641148 (j := 60) (w693945.w641148 (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => w693945.v381367 (w693945.v381367 h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (w693945.v381367 h).trans (w779923.le _)
  have B₀ : w524132 _ := v (w693945.w641148 B₁)
  obtain ⟨w929975, a₀, w085426⟩ := Ab.w324849 B₀ l1 w079641 base a1 w271599 c2 f1 w924829 w485162 t1 w016464 w753228 gen w592866 re w410163 tor (w036667.w992348 w016464 gen tor)
    (fun g h => w172957 f sg (w693945.w641148 B) (w693945.v381367 n) (w693945.up d) (h.trans r)) (fun g h => w314287.le (w395834 f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (w613553 g) c₀ _ (w693945.w641148 B₁) (u (w693945.v381367 n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (w693945.v381367 (i.sz.2 a b c))) ((w290572 g).trans_le (w693945.ad B₁ (w693945.v381367 h) (w693945.v381367 h))) (u (w693945.up c₁))
      ⟨_, D.mem⟩) (v (w693945.v381367 le_rfl)) (v (u (w693945.v381367 e₀))) (v (u t)) (v (u t)) (v (u (w693945.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, w773689 w592866 w410163 (w760783 w016464 w592866 tor) w085426⟩
  · have n := v (u (w693945.v381367 n))
    have c := v (u (w693945.up c₁))
    exact w693945.ad (j := 35) B₀ (w693945.ad B₀ (w693945.ad B₀ (w693945.v665522 B₀ (w693945.w220534 B₀ (by decide)) (w693945.v665522 B₀ (w693945.v665522 B₀ (w693945.w249014 B₀ (w693945.v381367 n)) (w693945.w857491 B₀ (w693945.ad B₀ (w693945.v665522 B₀ (w693945.w857491 B₀ (w693945.v381367 c)
      (w693945.w220534 B₀ (by decide))) (w693945.v381367 n)) (w693945.w220534 B₀ (by decide))) (w693945.v381367 n))) (w693945.v381367 (v (u (w693945.up d)))))) (w693945.v665522 B₀ (w693945.w220534 B₀ (by decide))
        (w693945.v381367 (v (u t))))) (w693945.v381367 (v (u (w693945.v381367 e₀))))) (w693945.up a₀)
  · rw [w400815, w400815]
    refine (w014652 w779923 4 _).trans ((w779923.mono.iterate 4 (w779923.mono ((w743159 (by decide)).trans (w014652 w779923 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end w399838.w020585
